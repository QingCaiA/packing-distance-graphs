import Close
import Routes
import TileX
import Transition

namespace Pack

theorem Link.mirror {P L u : Nat} {s : Int} {b : Ink} (a : Link P L b u s) :
    Link P L (fun x y => b x (-y)) u (-s) := by
  obtain ⟨f,h⟩ := a
  refine ⟨fun x y => f x (-y), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hx hx'
    exact h.strip.range x (-y) hx hx'
  · intro x z y t hx hx' hz hz' he hn
    have hh := h.strip.sep x z (-y) (-t) hx hx' hz hz' he (by omega)
    omega
  · intro x y hx hx'
    exact h.left _ _ hx hx'
  · intro x y hx hx'
    rw [h.right _ _ hx hx', show -y+s = -(y + -s) by omega]

theorem Link.weaken {P Q L u : Nat} {s : Int} {b : Ink} (a : Link P L b u s)
    (hq : P ≤ Q) : Link Q L b u s := by
  obtain ⟨f,h⟩ := a
  refine ⟨f, ⟨?_,h.strip.sep⟩, h.left, h.right⟩
  intro x y hx hx'
  have := h.strip.range x y hx hx'
  omega

/-- Repair the other even residue difference with one width-49 block. -/
theorem equalParity (u : Nat) (r : Int) (hu : 339 ≤ u) (hp : (u:Int)%2 = r%2) :
    Link 21 24 boundary u r := by
  by_cases ha : (u:Int)%4 = r%4
  · exact (aligned u r (by omega) ha).weaken (by decide)
  · have a := aligned (u-49) (r+1) (by omega) (by omega)
    have e := (a.weaken (Q:=21) (by decide)).add tileX (by decide)
    rwa [show u-49+49 = u by omega, show r+1 + -1 = r by omega] at e

/-- Two odd distances. The statement does not require an ordering of k and t. -/
theorem odd_odd {k t : Nat} (hc : Nat.gcd k t = 1) (hk : k%2 = 1)
    (ht : t%2 = 1) (h : 290 ≤ t) : Packs 19 k t := by
  by_cases ha : (t:Int)%4 = (k:Int)%4
  · exact (aligned t k h ha).close (by decide) (by omega) (by omega) hc
  · have e := (aligned t (-(k:Int)) h (by omega)).mirror
    rw [Int.neg_neg] at e
    exact e.close (by decide) (by omega) (by omega) hc

/-- If removing the transition leaves an odd width, reflection still suffices. -/
theorem odd_even {k t : Nat} (hc : Nat.gcd k t = 1) (hk : k%2 = 1)
    (ht : t%2 = 0) (h : 363 ≤ t) : Packs 26 k t := by
  have et : t-73+73 = t := by omega
  have hc' : Nat.gcd k (t-73+73) = 1 := by rwa [et]
  rw [← et]
  by_cases ha : ((t-73:Nat):Int)%4 = (k:Int)%4
  · exact exceptional (aligned (t-73) k (by omega) ha) parityBreak
      (by decide) (by decide) (by omega) (by omega) hc'
  · have e := (aligned (t-73) (-(k:Int)) (by omega) (by omega)).mirror
    rw [Int.neg_neg] at e
    have d := parityBreak.mirror
    rw [Int.neg_zero] at d
    exact exceptional e d (by decide) (by decide) (by omega) (by omega) hc'

/-- Either parity mismatch, with a uniform threshold. -/
theorem opposite {k t : Nat} (hc : Nat.gcd k t = 1) (hp : k%2 ≠ t%2)
    (h : 412 ≤ t) : Packs 26 k t := by
  have et : t-73+73 = t := by omega
  have hc' : Nat.gcd k (t-73+73) = 1 := by rwa [et]
  rw [← et]
  exact exceptional (equalParity (t-73) k (by omega) (by omega)) parityBreak
    (by decide) (by decide) (by omega) (by omega) hc'

theorem even_odd {k t : Nat} (hc : Nat.gcd k t = 1) (hk : k%2 = 0)
    (ht : t%2 = 1) (h : 412 ≤ t) : Packs 26 k t :=
  opposite hc (by omega) h

theorem unit_odd (t : Nat) (ht : t%2 = 1) (h : 291 ≤ t) : Packs 19 1 t :=
  odd_odd (by simp) (by decide) ht (by omega)

theorem unit_even (t : Nat) (ht : t%2 = 0) (h : 364 ≤ t) : Packs 26 1 t :=
  odd_even (by simp) (by decide) ht (by omega)

end Pack
