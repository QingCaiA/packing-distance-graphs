import Join
import Graph

namespace Pack

variable {P L w k : Nat} {b f : Ink}

def wrap (w : Nat) (s : Int) (f : Ink) : Ink :=
  fun x y => f (x%w) (y+(x/w)*s)

private theorem wrap_move {s : Int} (hw : 0 < (w:Int)) (x y n : Int) :
    wrap w s f (x+n*w) y = wrap w s f x (y+n*s) := by
  unfold wrap
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ (by omega)]
  congr 1
  grind

private theorem wrap_first {s : Int} {x y : Int} (hx : 0 ≤ x) (hx' : x < w) :
    wrap w s f x y = f x y := by
  have h := (Int.ediv_emod_unique (a:=x) (q:=0) (r:=x) (b:=w) (by omega)).mpr
    ⟨by simp,hx,hx'⟩
  simp only [wrap, h.1, h.2, Int.zero_mul, Int.add_zero]

private theorem Band.local_sep {s : Int} (a : Band P L b w s f)
    (hw : P ≤ w) (hp : 0 < (w:Int))
    (front : ∀ x y : Int, 0 ≤ x → x < P → f x y ≤ L)
    (x z y t : Int) (hx : 0 ≤ x) (hx' : x < w) (hz : x ≤ z)
    (he : wrap w s f x y = wrap w s f z t) (hn : x ≠ z ∨ y ≠ t) :
    wrap w s f x y < (x-z).natAbs + (y-t).natAbs := by
  rw [wrap_first hx hx'] at he ⊢
  have hr := a.strip.range x y hx (by omega)
  by_cases far : (P:Int) < z-x
  · omega
  by_cases hz' : z < w
  · rw [wrap_first (by omega) hz'] at he
    exact a.strip.sep _ _ _ _ hx (by omega) (by omega) (by omega) he hn
  have h : wrap w s f z t = f (z-w) (t+s) := by
    have m := wrap_move (s:=s) (f:=f) hp (z-w) t 1
    rw [Int.one_mul, Int.one_mul, Int.sub_add_cancel, wrap_first (x:=z-w) (by omega) (by omega)] at m
    exact m
  rw [h] at he
  by_cases hl : z-w < L
  · rw [a.left _ _ (by omega) hl, ← a.right _ _ (by omega) hl, Int.sub_add_cancel] at he
    exact a.strip.sep _ _ _ _ hx (by omega) (by omega) (by omega) he hn
  · have := front (z-w) (t+s) (by omega) (by omega)
    omega

/-- Close a strip around a cylinder with vertical shift k. When P > L,
    the first P columns must use only colors at most L. -/
theorem Band.close (a : Band P L b w k f) (hw : P ≤ w) (hp : 0 < w)
    (front : ∀ x y : Int, 0 ≤ x → x < P → f x y ≤ L)
    (hc : Nat.gcd k w = 1) : Packs P k w := by
  have hw' : 0 < (w:Int) := by omega
  have ord (x z y t : Int) (hz : x ≤ z)
      (he : wrap w k f x y = wrap w k f z t) (hn : x ≠ z ∨ y ≠ t) :
      wrap w k f x y < (x-z).natAbs + (y-t).natAbs := by
    let n := x / w
    let u := x % w
    let v := z - n*w
    have ex : u+n*w = x := by
      unfold u n
      rw [Int.mul_comm, Int.emod_add_mul_ediv]
    have ez : v+n*w = z := by unfold v; omega
    have hu : 0 ≤ u := Int.emod_nonneg _ (by omega)
    have hu' : u < w := Int.emod_lt_of_pos _ hw'
    rw [← ex, ← ez, wrap_move hw', wrap_move hw'] at he
    rw [← ex, wrap_move hw']
    have hh := a.local_sep hw hw' front u v _ _ hu hu' (by omega) he (by omega)
    rwa [show u-v = u+n*w-z by omega, show y+n*k-(t+n*k) = y-t by omega] at hh
  refine descend hc (wrap w k f) ?_ ?_ ?_
  · intro x y
    have := Int.emod_lt_of_pos x hw'
    exact a.strip.range _ _ (Int.emod_nonneg _ (by omega)) (by omega)
  · intro x z y t he hn
    by_cases h : x ≤ z
    · exact ord _ _ _ _ h he hn
    · have := ord z x t y (by omega) he.symm (by omega)
      omega
  · intro x y
    simpa only [Int.one_mul] using wrap_move (s:=k) (f:=f) hw' x y 1

theorem Link.close (a : Link P L b w k) (hl : P ≤ L) (hw : P ≤ w) (hp : 0 < w)
    (hc : Nat.gcd k w = 1) : Packs P k w := by
  obtain ⟨f,h⟩ := a
  apply h.close hw hp _ hc
  intro x y hx hx'
  have := h.strip.range x y hx (by omega)
  omega

/-- One exceptional block of a larger palette may close an ordinary chain. -/
theorem exceptional {Q v : Nat} (a : Link P L b w k) (d : Link Q L b v 0)
    (hl : P ≤ L) (hq : P ≤ Q) (hw : Q ≤ w) (hp : 0 < w)
    (hc : Nat.gcd k (w+v) = 1) : Packs Q k (w+v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,j⟩ := d
  have hj := h.join j hl hq
  rw [Int.add_zero] at hj
  apply hj.close (by omega) (by omega) _ hc
  intro x y hx hx'
  rw [h.splice_left j _ _ (by omega)]
  have := h.strip.range x y hx (by omega)
  omega

end Pack
