import Std

/-! Descent of a packing of the square lattice to an integer distance graph. -/

namespace Pack

/-- The two allowed absolute differences between distinct integer vertices. -/
def D (k t : Nat) (i j : Int) : Prop :=
  i ≠ j ∧ ((j-i).natAbs = k ∨ (j-i).natAbs = t)

/-- An arbitrary walk, including walks that revisit a vertex. -/
inductive Walk (k t : Nat) : Int → Int → Nat → Prop where
  | nil (i : Int) : Walk k t i i 0
  | cons {i j l : Int} {n : Nat} : D k t i j → Walk k t j l n → Walk k t i l (n+1)

/-- Distinct vertices of color r must be more than r edges apart. -/
def Packs (P k t : Nat) : Prop :=
  ∃ c : Int → Nat, (∀ i, 1 ≤ c i ∧ c i ≤ P) ∧
    ∀ i j n, i ≠ j → c i = c j → Walk k t i j n → c i < n

private theorem bezout (k t : Nat) :
    ∃ a b : Int, a * k + b * t = (Nat.gcd k t : Int) := by
  induction k, t using Nat.gcd.induction with
  | H0 t => exact ⟨0, 1, by simp⟩
  | H1 k t _ ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨b - a * (t / k : Nat), a, ?_⟩
    rw [Nat.gcd_rec, ← e]
    have h := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div t k)
    simp only [Int.natCast_add, Int.natCast_mul] at h
    grind

private theorem shift {k t : Nat} {f : Int → Int → Nat}
    (hp : ∀ x y : Int, f (x+t) y = f x (y+k)) (x y z : Int) :
    f (x + z*t) (y - z*k) = f x y := by
  have pos (x y : Int) (n : Nat) :
      f (x + n*t) (y - n*k) = f x y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x + ((n+1 : Nat) : Int)*t = (x + n*t) + t by grind]
      rw [hp, show y - ((n+1 : Nat) : Int)*k + k = y - n*k by grind, ih]
  cases z with
  | ofNat n => exact pos x y n
  | negSucc n =>
    rw [Int.negSucc_eq]
    have h := pos (x + -(↑n + 1)*t) (y - -(↑n + 1)*k) (n+1)
    rw [show x + -(↑n + 1)*t + ((n+1 : Nat) : Int)*t = x by grind,
        show y - -(↑n + 1)*k - ((n+1 : Nat) : Int)*k = y by grind] at h
    exact h.symm

private theorem edge_lift {k t : Nat} {i j : Int} (e : D k t i j)
    (x y : Int) (hi : i = x*k + y*t) :
    ∃ u v : Int, j = u*k + v*t ∧ (x-u).natAbs + (y-v).natAbs ≤ 1 := by
  rcases e.2 with h|h <;> rw [Int.natAbs_eq_iff] at h
  · rcases h with h|h
    · exact ⟨x+1, y, by grind, by omega⟩
    · exact ⟨x-1, y, by grind, by omega⟩
  · rcases h with h|h
    · exact ⟨x, y+1, by grind, by omega⟩
    · exact ⟨x, y-1, by grind, by omega⟩

private theorem walk_lift {k t n : Nat} {i j : Int} (w : Walk k t i j n)
    (x y : Int) (hi : i = x*k + y*t) :
    ∃ u v : Int, j = u*k + v*t ∧ (x-u).natAbs + (y-v).natAbs ≤ n := by
  induction w generalizing x y with
  | nil => exact ⟨x, y, hi, by simp⟩
  | cons edge _ ih =>
    obtain ⟨u,v,hj,h1⟩ := edge_lift edge x y hi
    obtain ⟨p,q,hl,hn⟩ := ih u v hj
    refine ⟨p, q, hl, ?_⟩
    have tri (a b c : Int) : (a-c).natAbs ≤ (a-b).natAbs + (b-c).natAbs := by
      rw [show a-c = (a-b)+(b-c) by omega]
      exact Int.natAbs_add_le _ _
    have := tri x u p
    have := tri y v q
    omega

/-- A lattice packing invariant under the helical period (t, -k) descends
    along the map (x, y) ↦ x*k + y*t. -/
theorem descend {P k t : Nat} (h : Nat.gcd k t = 1) (f : Int → Int → Nat)
    (hr : ∀ x y, 1 ≤ f x y ∧ f x y ≤ P)
    (hs : ∀ x x' y y' : Int, f x y = f x' y' → (x ≠ x' ∨ y ≠ y') →
      f x y < (x-x').natAbs + (y-y').natAbs)
    (hp : ∀ x y : Int, f (x+t) y = f x (y+k)) : Packs P k t := by
  obtain ⟨a,b,hab⟩ := bezout k t
  rw [h, Int.natCast_one] at hab
  let c (i : Int) := f (a*i) (b*i)
  have pull (x y : Int) : c (x*k + y*t) = f x y := by
    unfold c
    rw [show a*(x*k+y*t) = x + (a*y-b*x)*t by grind,
        show b*(x*k+y*t) = y - (a*y-b*x)*k by grind]
    exact shift hp _ _ _
  refine ⟨c, fun i => hr _ _, ?_⟩
  intro i j n hij hc w
  have hi : i = a*i*k + b*i*t := by grind
  obtain ⟨u,v,hj,hbound⟩ := walk_lift w (a*i) (b*i) hi
  rw [hj, pull] at hc
  have diff : a*i ≠ u ∨ b*i ≠ v := by
    by_cases e : a*i = u
    · exact Or.inr (fun e' => hij (by rw [hi, e, e', ← hj]))
    · exact Or.inl e
  exact Nat.lt_of_lt_of_le (hs _ _ _ _ hc diff) hbound

private theorem edge_div {k t d : Nat} {i j : Int} (hd : 0 < d)
    (e : D (d*k) (d*t) i j) :
    D k t (i / d) (j / d) ∧ j = i + (j/d - i/d)*d := by
  have step : ∃ u : Int, j = i + u*d ∧ (u.natAbs = k ∨ u.natAbs = t) := by
    rcases e.2 with h|h <;> rw [Int.natAbs_eq_iff, Int.natCast_mul] at h
    · rcases h with h|h
      · exact ⟨k, by grind, by simp⟩
      · exact ⟨-(k : Int), by grind, by simp⟩
    · rcases h with h|h
      · exact ⟨t, by grind, by simp⟩
      · exact ⟨-(t : Int), by grind, by simp⟩
  obtain ⟨u,hu,hs⟩ := step
  have diff : j / d - i / d = u := by
    rw [hu, Int.add_mul_ediv_right _ _ (by omega)]
    omega
  have ne : i / d ≠ j / d := by
    intro he
    have hz : u = 0 := by omega
    exact e.1 (by simpa [hz] using hu.symm)
  exact ⟨⟨ne, by rw [diff]; exact hs⟩, by rw [diff]; exact hu⟩

private theorem walk_div {k t d n : Nat} {i j : Int} (hd : 0 < d)
    (w : Walk (d*k) (d*t) i j n) :
    Walk k t (i / d) (j / d) n ∧ j = i + (j/d - i/d)*d := by
  induction w with
  | nil => exact ⟨.nil _, by simp⟩
  | cons e _ ih =>
    obtain ⟨e', he⟩ := edge_div hd e
    obtain ⟨w', hw⟩ := ih
    exact ⟨.cons e' w', by grind⟩

/-- Pull a packing back by integer division after scaling both distances. -/
theorem scale {P k t d : Nat} (h : Packs P k t) (hd : 0 < d) :
    Packs P (d*k) (d*t) := by
  obtain ⟨c,hr,hs⟩ := h
  refine ⟨fun i => c (i / d), fun i => hr _, ?_⟩
  intro i j n hij hc w
  obtain ⟨w', he⟩ := walk_div hd w
  have ne : i / d ≠ j / d := by
    intro eq
    exact hij (by simpa [eq] using he.symm)
  exact hs _ _ n ne hc w'

end Pack
