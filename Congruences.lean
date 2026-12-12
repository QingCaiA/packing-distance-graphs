import Results
import TileU
import TileV
import TileI
import TileJ
import TileK
import TileL
import TileM
import TileN
import TileO

namespace Pack

theorem spacer18 : Link 18 24 boundary 24 0 := by
  exact of_checks (cs:=seed ++ seed) (H:=24) (base:=seed)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

/-- A two-choice word of length n can correct the remaining half-period. -/
theorem twoChoice (n : Nat) (hn : 0 < n) (r : Int) (hr : r%12 = (n:Int)%12) :
    Link 18 24 boundary (n*77) r := by
  have build (s : Int) (a : Link 18 24 boundary 77 s) (m : Nat) :
      Link 18 24 boundary ((m+1)*77) (s+m) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      have h := ih.add tileU (by decide)
      rw [Nat.succ_mul (m+1),Int.natCast_succ,← Int.add_assoc]
      exact h
  have hw : (n-1+1)*77 = n*77 := by omega
  by_cases h : r%24 = (n:Int)%24
  · have b := build 1 tileU (n-1)
    rw [hw] at b
    exact b.shift cycle (by omega)
  · have b := build (-11) tileV (n-1)
    rw [hw] at b
    exact b.shift cycle (by omega)

/-- Width-dependent version, including small eligible widths. -/
theorem slope18 {k t n : Nat} (hc : Nat.gcd k t = 1)
    (hn : 0 < n) (hw : n*77 ≤ t) (ht : t%24 = (n*77)%24)
    (hr : k%12 = n%12 ∨ ((-(k:Int))%12 = (n:Int)%12)) :
    Packs 18 k t := by
  rcases hr with h|h
  · have e := extend (twoChoice n hn k (by omega)) (by decide)
      spacer18 cycle (u:=t) (r:=k) (by omega) ht.symm rfl
    exact e.close (by decide) (by omega) (by omega) hc
  · have e := extend (twoChoice n hn (-(k:Int)) h) (by decide)
      spacer18 cycle (u:=t) (r:=-(k:Int)) (by omega) ht.symm rfl
    have a := e.mirror
    rw [Int.neg_neg] at a
    exact a.close (by decide) (by omega) (by omega) hc

def small : List Step := [(77,1), (77,-11), (107,7), (109,5), (113,-11), (113,1), (117,-3), (121,-7), (121,5)]

theorem small_ok : ∀ a ∈ small, Link 18 24 boundary a.1 a.2 := by
  intro a h
  simp only [small,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tileU
  · exact tileV
  · exact tileI
  · exact tileJ
  · exact tileK
  · exact tileL
  · exact tileM
  · exact tileN
  · exact tileO

def oddRoutes : List (List (List Step)) :=
 [  [[(121,5)], [(121,-7)]],
  [[(77,1),(77,1),(113,1)], [(77,1),(77,1),(113,-11)]],
  [[(77,1)], [(77,-11)]],
  [[(77,1),(77,-11),(117,-3)], [(77,1),(77,1),(117,-3)]],
  [[(77,1),(107,7),(113,1)], [(77,1),(107,7),(113,-11)]],
  [[(107,7)], [(77,1),(77,1),(121,-7)]],
  [[(109,5)], [(77,-11),(107,7),(117,-3)]],
  [[(77,1),(77,1),(77,1)], [(77,1),(77,1),(77,-11)]],
  [[(113,1)], [(113,-11)]],
  [[(77,1),(109,5),(121,5)], [(77,1),(109,5),(121,-7)]],
  [[(77,1),(77,1),(107,7)], [(117,-3)]],
  [[(77,1),(77,1),(109,5)], [(77,1),(77,-11),(109,5)]]]

def oddRoute (i j : Nat) := (oddRoutes.getD i []).getD j []

def Good18 (i j : Nat) (l : List Step) : Prop :=
  l ≠ [] ∧ (∀ a ∈ l, a ∈ small) ∧ width l ≤ 307 ∧
  width l % 24 = 2*i+1 ∧ drift l % 24 = (5*(2*(i:Int)+1))%12 + 12*j

instance (i j : Nat) (l : List Step) : Decidable (Good18 i j l) := by
  unfold Good18
  infer_instance

set_option maxHeartbeats 40000000 in
theorem oddRoutes_ok : ∀ i ∈ List.range 12, ∀ j ∈ List.range 2,
    Good18 i j (oddRoute i j) := by decide +kernel

theorem family18 (u : Nat) (r : Int) (hu : 284 ≤ u) (ho : u%2 = 1)
    (ha : (5*(u:Int))%12 = r%12) : Link 18 24 boundary u r := by
  let i := u%24/2
  let j := ((r%24)/12).toNat
  have hi : i < 12 := by unfold i; omega
  have hj : j < 2 := by unfold j; omega
  obtain ⟨hn,hm,hw,he,hr⟩ := oddRoutes_ok i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  apply extend (chain (by decide) small_ok hm hn) (by decide) spacer18 cycle (by omega)
  · unfold i j at *; omega
  · unfold i j at *; omega

theorem congruent18 {k t : Nat} (hc : Nat.gcd k t = 1) (ht : t%2 = 1)
    (h : 284 ≤ t) (hr : t%12 = (5*k)%12 ∨ (t+5*k)%12 = 0) :
    Packs 18 k t := by
  rcases hr with h'|h'
  · exact (family18 t k h ht (by omega)).close (by decide) (by omega) (by omega) hc
  · have e := (family18 t (-(k:Int)) h ht (by omega)).mirror
    rw [Int.neg_neg] at e
    exact e.close (by decide) (by omega) (by omega) hc

theorem unit18 (t : Nat) (h : 284 ≤ t) (hr : t%12 = 5 ∨ t%12 = 7) :
    Packs 18 1 t := by
  apply congruent18 (by simp) (by omega) h
  omega

end Pack
