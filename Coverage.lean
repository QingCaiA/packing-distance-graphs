import Join

namespace Pack

abbrev Step := Nat × Int

def width : List Step → Nat
  | [] => 0
  | a :: l => a.1 + width l

def drift : List Step → Int
  | [] => 0
  | a :: l => a.2 + drift l

variable {b : Ink} {P L D H : Nat}

theorem chain {steps word : List Step} (hl : P ≤ L)
    (hs : ∀ a ∈ steps, Link P L b a.1 a.2)
    (hm : ∀ a ∈ word, a ∈ steps) (hn : word ≠ []) :
    Link P L b (width word) (drift word) := by
  induction word with
  | nil => exact False.elim (hn rfl)
  | cons x xs ih =>
    have a := hs x (hm x (by simp))
    cases xs with
    | nil => simpa [width,drift] using a
    | cons y ys =>
      have e := ih (fun z hz => hm z (List.mem_cons_of_mem _ hz)) (by simp)
      exact a.add e hl

theorem pump {w : Nat} {s : Int} (a : Link P L b w s)
    (hl : P ≤ L) (h : Link P L b D 0) (n : Nat) :
    Link P L b (w + n*D) s := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa only [Nat.succ_mul, ← Nat.add_assoc, Int.add_zero] using ih.add h hl

/-- A representative for a residue gives the entire arithmetic tail. -/
theorem extend {u w : Nat} {s r : Int}
    (a : Link P L b w s) (hl : P ≤ L) (h : Link P L b D 0) (hb : Period b H)
    (hu : w < u + D) (e : w%D = u%D) (er : s%H = r%H) :
    Link P L b u r := by
  have hw := Nat.mod_add_div w D
  have ht := Nat.mod_add_div u D
  have hq : w/D ≤ u/D := by
    apply Classical.byContradiction
    intro hn
    have hi := Nat.mul_le_mul_left D (show u/D + 1 ≤ w/D by omega)
    rw [Nat.mul_add,Nat.mul_one] at hi
    omega
  have eq : w+(u/D-w/D)*D = u := by
    rw [Nat.mul_comm _ D, Nat.mul_sub]
    have := Nat.mul_le_mul_left D hq
    omega
  have z := (pump a hl h (u/D-w/D)).shift hb er
  rwa [eq] at z

private theorem bounded {A : Type} (xs : List A) (R : A → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ n, R x n) :
    ∃ m, ∀ x ∈ xs, ∃ n, n ≤ m ∧ R x n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := h x (by simp)
    obtain ⟨v,hv⟩ := ih (fun z hz => h z (by simp [hz]))
    refine ⟨max u v, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact ⟨u, by omega, hu⟩
    · obtain ⟨n,e,g⟩ := hv z h'
      exact ⟨n,by omega,g⟩

/-- Exact eventual coverage criterion for a fixed boundary with a spacer.
    The criterion concerns existence of compatible strips, not all graph colorings. -/
theorem coverage_iff (hl : P ≤ L) (h : Link P L b D 0) (hb : Period b H)
    (hD : 0 < D) (hH : 0 < H) (wanted : Nat → Int → Prop) :
    (∃ C : Nat, ∀ (u : Nat) (r : Int), C ≤ u →
      wanted (u%D) (r%H) → Link P L b u r) ↔
    (∀ i : Nat, i < D → ∀ j : Int, 0 ≤ j → j < H → wanted i j →
      ∃ w s, w%D = i ∧ s%(H:Int) = j ∧ Link P L b w s) := by
  constructor
  · rintro ⟨C,hc⟩ i hi j hj hj' hw
    have hm : (i+C*D)%D = i := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hn : j%(H:Int) = j := Int.emod_eq_of_lt hj hj'
    refine ⟨i+C*D,j,hm,hn,hc _ _ ?_ ?_⟩
    · have := Nat.mul_le_mul_left C hD
      omega
    · rwa [hm,hn]
  · intro all
    let prop (i j w : Nat) := wanted i j →
      ∃ s : Int, w%D = i ∧ s%(H:Int) = j ∧ Link P L b w s
    have aux (i : Nat) (hi : i ∈ List.range D) :
        ∃ m, ∀ j ∈ List.range H, ∃ w, w ≤ m ∧ prop i j w := by
      apply bounded
      intro j hj
      by_cases hw : wanted i j
      · obtain ⟨w,s,hw'⟩ := all i (List.mem_range.mp hi) j (by omega)
          (by have := List.mem_range.mp hj; omega) hw
        exact ⟨w,fun _ => ⟨s,hw'⟩⟩
      · exact ⟨0,fun h' => (hw h').elim⟩
    obtain ⟨C,hC⟩ := bounded (List.range D)
      (fun i m => ∀ j ∈ List.range H, ∃ w, w ≤ m ∧ prop i j w) aux
    refine ⟨C, ?_⟩
    intro u r hu hw
    have hn := Int.emod_nonneg r (show (H:Int) ≠ 0 by omega)
    have hr := Int.emod_lt_of_pos r (show 0 < (H:Int) by omega)
    obtain ⟨m,hm,hm'⟩ := hC (u%D) (List.mem_range.mpr (Nat.mod_lt _ hD))
    obtain ⟨w,hw',hp⟩ := hm' (r%H).toNat (List.mem_range.mpr (by omega))
    unfold prop at hp
    rw [Int.toNat_of_nonneg hn] at hp
    obtain ⟨s,e,er,a⟩ := hp hw
    exact extend a hl h hb (by omega) e er

end Pack
