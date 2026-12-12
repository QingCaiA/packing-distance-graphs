import Strips

namespace Pack

/-- Compare the first P columns of a, shifted vertically by s, with b starting at w. -/
def matchCheck (H P w : Nat) (s : Int) (a b : List (List Nat)) : Bool :=
  Nat.ble 1 H && (List.range P).all fun x =>
    (List.range H).all fun y =>
      Nat.beq (pixel H a x (y + s)) (pixel H b (x + (w : Int)) y)

theorem match_sound {H P w s a b} (hc : matchCheck H P w s a b = true) :
    ∀ x y : Int, 0 ≤ x → x < P → pixel H a x (y+s) = pixel H b (x+w) y := by
  simp only [matchCheck, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
    List.mem_range, Nat.beq_eq] at hc
  intro x y hx xp
  have hp : 0 < (H : Int) := by omega
  have hn := Int.emod_nonneg y (Int.ne_of_gt hp)
  have hl := Int.emod_lt_of_pos y hp
  have h := hc.2 x.toNat (by omega) (y % H).toNat (by omega)
  simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hn, pixel, Int.emod_add_emod,
    Int.emod_emod] using h

/-- Three vertical copies of the bit for each occupied row, in disjoint color blocks. -/
def bits (H : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, z :: zs =>
    let b := 3 * H * z + j
    2 ^ b ||| 2 ^ (b + H) ||| 2 ^ (b + H + H) ||| bits H (j + 1) zs

def window (i r d : Nat) : Nat :=
  if Nat.beq d 0 then ((2 ^ r - 1) <<< (i-r)) ||| ((2 ^ r - 1) <<< (i+1))
  else (2 ^ (r + r + 1) - 1) <<< (i-r)

/-- Test the radius c-d about the middle copy, excluding only the cell itself. -/
def rowScan (H c y d : Nat) (zs : List Nat) : Bool :=
  Nat.beq (bits H 0 zs &&& window (3 * H * c + y + H) (c-d) d) 0

/-- No check is necessary past horizontal offset c. -/
def colScan (H c y : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | d, z :: zs => !Nat.ble d c ||
    (rowScan H c y d z && colScan H c y (d+1) zs)

def visit (P H : Nat) (cs : List (List Nat)) : Nat → List Nat → Bool
  | y, [] => Nat.beq y H
  | y, c :: zs => Nat.ble 1 c && Nat.ble c P && Nat.ble (c + 1) H &&
    colScan H c y 0 cs && visit P H cs (y+1) zs

/-- Kernel-reducible packing test on a strip with vertical period H. -/
def check (P H : Nat) : List (List Nat) → Bool
  | [] => Nat.ble 1 H
  | z :: zs => visit P H (z :: zs) 0 z && check P H zs

private def Safe (H c y d j : Nat) : Prop :=
  (d = 0 ∧ j = y) ∨
   ((c + y + 1 ≤ j + d ∨ c + j + 1 ≤ y + d) ∧
    c + y + 1 ≤ j + d + H ∧ c + j + 1 ≤ y + d + H)

private theorem bits_hit {H c j : Nat} {zs : List Nat}
    (hp : 1 ≤ c) (k : Nat) (heq : zs.getD k 0 = c)
    (w : Nat) (hw : w = 0 ∨ w = H ∨ w = H + H) :
    (bits H j zs).testBit (3 * H * c + (j+k) + w) = true := by
  induction zs generalizing j k with
  | nil =>
    simp [List.getD_eq_getElem?_getD] at heq
    omega
  | cons z zs ih =>
    rw [bits]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    cases k with
    | zero =>
      rw [List.getD_cons_zero] at heq
      subst z
      left
      omega
    | succ k =>
      rw [List.getD_cons_succ] at heq
      right
      rw [show j + k.succ = j + 1 + k by omega]
      exact ih k heq

private theorem window_sound {i r d t N : Nat} (hi : r ≤ i) (hb : N.testBit t = true)
    (hm : N &&& window i r d = 0) : (d = 0 ∧ t = i) ∨ t+r < i ∨ i+r < t := by
  have ht := congrArg (fun n : Nat => n.testBit t) hm
  rw [Nat.testBit_and, hb, Bool.true_and, Nat.zero_testBit] at ht
  unfold window at ht
  split at ht
  · rename_i hd
    rw [Nat.beq_eq] at hd
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ht
    omega
  · simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at ht
    omega

private theorem row_sound {H c y d : Nat} {zs : List Nat}
    (hp : 1 ≤ c) (hc : c < H) (hy : y < H) (hd : d ≤ c)
    (hs : rowScan H c y d zs = true)
    (k : Nat) (hk : k < H) (heq : zs.getD k 0 = c) : Safe H c y d k := by
  rw [rowScan, Nat.beq_eq] at hs
  have hi : c-d ≤ 3 * H * c + y + H := by omega
  have h₀ := window_sound hi (bits_hit hp k heq 0 (Or.inl rfl)) hs
  have h₁ := window_sound hi (bits_hit hp k heq H (Or.inr (Or.inl rfl))) hs
  have h₂ := window_sound hi (bits_hit hp k heq (H+H) (Or.inr (Or.inr rfl))) hs
  unfold Safe
  omega

private theorem col_sound {H c y d : Nat} {cs : List (List Nat)}
    (hp : 1 ≤ c) (hc : c < H) (hy : y < H) (hs : colScan H c y d cs = true)
    (n j : Nat) (hj : j < H) (heq : (cs.getD n []).getD j 0 = c)
    (hsmall : d + n ≤ c) : Safe H c y (d+n) j := by
  induction cs generalizing d n with
  | nil =>
    simp [List.getD_eq_getElem?_getD] at heq
    omega
  | cons z zs ih =>
    have hb : Nat.ble d c = true := Nat.ble_eq.mpr (by omega)
    simp only [colScan, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
    cases n with
    | zero =>
      rw [List.getD_cons_zero] at heq
      simpa only [Nat.add_zero] using row_sound hp hc hy (by omega) hs.1 j hj heq
    | succ n =>
      rw [List.getD_cons_succ] at heq
      rw [show d + n.succ = d + 1 + n by omega]
      exact ih hs.2 n heq (by omega)

private theorem visit_sound {P H y : Nat} {cs : List (List Nat)} {z : List Nat}
    (hv : visit P H cs y z = true) (i : Nat) (hi : y + i < H) :
    1 ≤ z.getD i 0 ∧ z.getD i 0 ≤ P ∧ z.getD i 0 < H ∧
    colScan H (z.getD i 0) (y+i) 0 cs = true := by
  induction z generalizing y i with
  | nil =>
    rw [visit, Nat.beq_eq] at hv
    omega
  | cons c zs ih =>
    simp only [visit, Bool.and_eq_true, Nat.ble_eq] at hv
    cases i with
    | zero =>
      rw [List.getD_cons_zero, Nat.add_zero]
      exact ⟨hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2⟩
    | succ i =>
      rw [List.getD_cons_succ, show y + i.succ = y + 1 + i by omega]
      exact ih hv.2 i (by omega)

private theorem cell_sound {P H : Nat} {cs : List (List Nat)}
    (hc : check P H cs = true) (x y : Nat) (hx : x < cs.length) (hy : y < H) :
    let c := (cs.getD x []).getD y 0
    1 ≤ c ∧ c ≤ P ∧ c < H ∧ colScan H c y 0 (cs.drop x) = true := by
  induction cs generalizing x with
  | nil => simp at hx
  | cons z zs ih =>
    rw [check, Bool.and_eq_true] at hc
    cases x with
    | zero =>
      simpa only [List.getD_cons_zero, List.drop_zero, Nat.zero_add] using
        visit_sound hc.1 y (by omega)
    | succ x =>
      simp only [List.length_cons] at hx
      simp only [List.getD_cons_succ, List.drop_succ_cons]
      exact ih hc.2 x (by omega)

/-- The wrap tests cover either ordering of the two vertical period indices. -/
private theorem safe_lift {H c d : Nat} {a b : Int}
    (hc : c < H) (hs : Safe H c (a % H).toNat d (b % H).toNat)
    (hne : d ≠ 0 ∨ a ≠ b) : c < d + (a-b).natAbs := by
  have hp : 0 < (H : Int) := by omega
  have ha := Int.emod_nonneg a (Int.ne_of_gt hp)
  have hb := Int.emod_nonneg b (Int.ne_of_gt hp)
  have ea := Int.emod_add_mul_ediv a (H : Int)
  have eb := Int.emod_add_mul_ediv b (H : Int)
  unfold Safe at hs
  by_cases hq : a / (H : Int) = b / H
  · rw [hq] at ea
    omega
  by_cases hlt : a / (H : Int) < b / H
  · have h := Int.mul_le_mul_of_nonneg_left
      (show a / (H : Int) + 1 ≤ b / H by omega) (Int.le_of_lt hp)
    rw [Int.mul_add, Int.mul_one] at h
    omega
  · have h := Int.mul_le_mul_of_nonneg_left
      (show b / (H : Int) + 1 ≤ a / H by omega) (Int.le_of_lt hp)
    rw [Int.mul_add, Int.mul_one] at h
    omega

private theorem check_pos {P H : Nat} {cs : List (List Nat)}
    (hc : check P H cs = true) : 0 < (H : Int) := by
  induction cs with
  | nil =>
    rw [check, Nat.ble_eq] at hc
    omega
  | cons z zs ih =>
    rw [check, Bool.and_eq_true] at hc
    exact ih hc.2

private theorem ordered_sep {P H : Nat} {cs : List (List Nat)} (hc : check P H cs = true)
    (x x' a b : Int) (hx : 0 ≤ x) (hx' : x < cs.length) (ho : x ≤ x')
    (heq : pixel H cs x a = pixel H cs x' b) (hne : x ≠ x' ∨ a ≠ b) :
    pixel H cs x a < (x-x').natAbs + (a-b).natAbs := by
  have hp := check_pos hc
  have hl := Int.emod_lt_of_pos a hp
  have h0 := cell_sound hc x.toNat (a % H).toNat (by omega) (by omega)
  dsimp only at h0
  unfold pixel at *
  let d := (x - x').natAbs
  by_cases hs : d ≤ (cs.getD x.toNat []).getD (a % H).toNat 0
  · have hget : ((cs.drop x.toNat).getD d []).getD (b % H).toNat 0 =
        (cs.getD x.toNat []).getD (a % H).toNat 0 := by
      rw [heq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
        show x.toNat + d = x'.toNat by unfold d; omega]
    have hlb := Int.emod_lt_of_pos b hp
    have hr := col_sound h0.1 h0.2.2.1 (by omega) h0.2.2.2 d (b % H).toNat (by omega) hget (by omega)
    rw [Nat.zero_add] at hr
    exact safe_lift h0.2.2.1 hr (by omega)
  · unfold d at hs
    omega

theorem check_sound {P H : Nat} {cs : List (List Nat)} (hc : check P H cs = true) :
    Strip P cs.length (pixel H cs) where
  range := by
    intro x y hx hxl
    have hp := check_pos hc
    have hl := Int.emod_lt_of_pos y hp
    have h := cell_sound hc x.toNat (y % H).toNat (by omega) (by omega)
    exact ⟨h.1, h.2.1⟩
  sep := by
    intro x x' a b hx hxl hx' hxl' heq hne
    by_cases ho : x ≤ x'
    · exact ordered_sep hc x x' a b hx hxl ho heq hne
    · have h := ordered_sep hc x' x b a hx' hxl' (by omega) heq.symm (by omega)
      omega

end Pack
