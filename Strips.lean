import Std

namespace Pack

structure Strip (P W : Nat) (f : Int → Int → Nat) : Prop where
  range : ∀ x y : Int, 0 ≤ x → x < W → 1 ≤ f x y ∧ f x y ≤ P
  sep : ∀ x x' y y' : Int, 0 ≤ x → x < W → 0 ≤ x' → x' < W →
    f x y = f x' y' → (x ≠ x' ∨ y ≠ y') → f x y < (x-x').natAbs + (y-y').natAbs

def pixel (H : Nat) (cs : List (List Nat)) (x y : Int) : Nat :=
  (cs.getD x.toNat []).getD (y % (H : Int)).toNat 0

theorem pixel_period (H : Nat) (cs : List (List Nat)) (x y : Int) :
    pixel H cs x (y+H) = pixel H cs x y := by
  simp [pixel, Int.add_emod_right]

end Pack
