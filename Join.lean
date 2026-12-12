import Strips

namespace Pack

abbrev Ink := Int → Int → Nat

/-- A block of net width w with two windows of length L. -/
structure Band (P L : Nat) (b : Ink) (w : Nat) (s : Int) (f : Ink) : Prop where
  strip : Strip P (w+L) f
  left : ∀ x y : Int, 0 ≤ x → x < L → f x y = b x y
  right : ∀ x y : Int, 0 ≤ x → x < L → f (x+w) y = b x (y+s)

def Link (P L : Nat) (b : Ink) (w : Nat) (s : Int) : Prop :=
  ∃ f, Band P L b w s f

variable {P Q L u v : Nat} {b f g : Ink} {s r : Int}

def splice (f g : Ink) (u : Nat) (s : Int) : Ink :=
  fun x y => if x < u then f x y else g (x-u) (y+s)

theorem Band.splice_left (a : Band P L b u s f) (d : Band Q L b v r g)
    (x y : Int) (hx : x < (u:Int)+L) : splice f g u s x y = f x y := by
  unfold splice
  split
  · rfl
  · rw [d.left _ _ (by omega) (by omega), ← a.right _ y (by omega) (by omega)]
    rw [Int.sub_add_cancel]

/-- It suffices for the overlap to cover the left-hand palette. -/
theorem Band.join (a : Band P L b u s f) (d : Band Q L b v r g)
    (hl : P ≤ L) (hq : P ≤ Q) :
    Band Q L b (u+v) (s+r) (splice f g u s) := by
  have right : ∀ x y : Int, (u:Int) ≤ x →
      splice f g u s x y = g (x-u) (y+s) := by
    intro x y h
    simp [splice, show ¬x < (u:Int) by omega]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hx h
    by_cases hu : x < (u:Int)
    · rw [a.splice_left d x y (by omega)]
      have := a.strip.range x y hx (by omega)
      omega
    · rw [right x y (by omega)]
      exact d.strip.range _ _ (by omega) (by omega)
  · intro x z y t hx hx' hz hz' he hn
    by_cases h1 : x < (u:Int)+L ∧ z < (u:Int)+L
    · rw [a.splice_left d _ _ h1.1, a.splice_left d _ _ h1.2] at he
      rw [a.splice_left d _ _ h1.1]
      exact a.strip.sep _ _ _ _ hx (by omega) hz (by omega) he hn
    by_cases h2 : (u:Int) ≤ x ∧ (u:Int) ≤ z
    · rw [right _ _ h2.1, right _ _ h2.2] at he
      rw [right _ _ h2.1]
      have hh := d.strip.sep _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        he (by omega)
      rwa [show x-u-(z-u) = x-z by omega, show y+s-(t+s) = y-t by omega] at hh
    by_cases hu : x < (u:Int)
    · rw [a.splice_left d _ _ (by omega)]
      have := a.strip.range x y hx (by omega)
      omega
    · rw [he, a.splice_left d _ _ (by omega)]
      have := a.strip.range z t hz (by omega)
      omega
  · intro x y h h'
    rw [a.splice_left d _ _ (by omega), a.left _ _ h h']
  · intro x y h h'
    rw [right _ _ (by omega), show x + ((u+v:Nat):Int) - u = x+v by omega,
        d.right _ _ h h', Int.add_assoc]

theorem Link.add (a : Link P L b u s) (d : Link P L b v r) (hl : P ≤ L) :
    Link P L b (u+v) (s+r) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := d
  exact ⟨_, h.join k hl (Nat.le_refl P)⟩

def Period (b : Ink) (H : Nat) : Prop := ∀ x y : Int, b x (y+H) = b x y

theorem Period.reduce {H : Nat} (hb : Period b H) (x y : Int) :
    b x (y%H) = b x y := by
  have hm : ∀ (n : Nat) (z : Int), b x (z+n*(H:Int)) = b x z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, hb, ih]
  have he : y%H + (y/H)*H = y := by
    rw [Int.mul_comm]; exact Int.emod_add_mul_ediv _ _
  by_cases hy : 0 ≤ y/H
  · have h := hm (y/H).toNat (y%H)
    rw [Int.toNat_of_nonneg hy, he] at h
    exact h.symm
  · have h := hm (-(y/H)).toNat y
    rw [Int.toNat_of_nonneg (by omega), Int.neg_mul,
      show y + -((y/H)*H) = y%H by omega] at h
    exact h

theorem Link.shift {H : Nat} (a : Link P L b u s) (hb : Period b H)
    (e : s%H = r%H) : Link P L b u r := by
  obtain ⟨f,h⟩ := a
  refine ⟨f,h.strip,h.left,?_⟩
  intro x y hx hL
  rw [h.right x y hx hL, ← hb.reduce x (y+s), ← hb.reduce x (y+r),
      Int.add_emod y s, Int.add_emod y r, e]

end Pack
