import Join
import Cert

namespace Pack

set_option maxHeartbeats 80000000
set_option maxRecDepth 12000

/-- Soukal–Holub's 24 by 24 pattern, with each printed row used as a column. -/
def seed : List (List Nat) :=
  [[1,2,1,3,1,2,1,10,1,4,1,9,1,2,1,3,1,2,1,5,1,4,1,14],
   [7,1,5,1,6,1,3,1,2,1,3,1,8,1,5,1,4,1,3,1,2,1,3,1],
   [1,3,1,2,1,4,1,7,1,5,1,2,1,3,1,2,1,11,1,6,1,10,1,2],
   [4,1,9,1,3,1,2,1,3,1,6,1,4,1,7,1,3,1,2,1,3,1,5,1],
   [1,2,1,15,1,5,1,11,1,2,1,3,1,2,1,17,1,5,1,4,1,2,1,3],
   [6,1,3,1,2,1,3,1,4,1,14,1,5,1,3,1,2,1,3,1,7,1,8,1],
   [1,5,1,4,1,16,1,2,1,3,1,2,1,10,1,4,1,13,1,2,1,3,1,2],
   [3,1,2,1,3,1,6,1,5,1,7,1,3,1,2,1,3,1,9,1,5,1,4,1],
   [1,7,1,10,1,2,1,3,1,2,1,4,1,6,1,5,1,2,1,3,1,2,1,11],
   [2,1,3,1,5,1,4,1,8,1,3,1,2,1,3,1,7,1,4,1,6,1,3,1],
   [1,4,1,2,1,3,1,2,1,9,1,5,1,11,1,2,1,3,1,2,1,12,1,5],
   [3,1,6,1,13,1,7,1,3,1,2,1,3,1,4,1,8,1,5,1,3,1,2,1],
   [1,2,1,3,1,2,1,5,1,4,1,15,1,2,1,3,1,2,1,10,1,4,1,9],
   [8,1,5,1,4,1,3,1,2,1,3,1,7,1,5,1,6,1,3,1,2,1,3,1],
   [1,3,1,2,1,11,1,6,1,10,1,2,1,3,1,2,1,4,1,7,1,5,1,2],
   [4,1,7,1,3,1,2,1,3,1,5,1,4,1,9,1,3,1,2,1,3,1,6,1],
   [1,2,1,17,1,5,1,4,1,2,1,3,1,2,1,14,1,5,1,11,1,2,1,3],
   [5,1,3,1,2,1,3,1,7,1,8,1,6,1,3,1,2,1,3,1,4,1,15,1],
   [1,10,1,4,1,9,1,2,1,3,1,2,1,5,1,4,1,16,1,2,1,3,1,2],
   [3,1,2,1,3,1,12,1,5,1,4,1,3,1,2,1,3,1,6,1,5,1,7,1],
   [1,6,1,5,1,2,1,3,1,2,1,11,1,7,1,10,1,2,1,3,1,2,1,4],
   [2,1,3,1,7,1,4,1,6,1,3,1,2,1,3,1,5,1,4,1,8,1,3,1],
   [1,11,1,2,1,3,1,2,1,13,1,5,1,4,1,2,1,3,1,2,1,9,1,5],
   [3,1,4,1,8,1,5,1,3,1,2,1,3,1,6,1,12,1,7,1,3,1,2,1]]

def boundary : Ink := pixel 24 seed

theorem cycle : Period boundary 24 := pixel_period 24 seed

theorem of_checks {P H w : Nat} {s : Int} {cs base : List (List Nat)}
    (len : cs.length = w+24) (good : check P H cs = true)
    (lo : matchCheck H 24 0 0 base cs = true)
    (hi : matchCheck H 24 w s base cs = true)
    (hb : pixel H base = boundary) :
    Link P 24 boundary w s := by
  refine ⟨pixel H cs, ?_, ?_, ?_⟩
  · rw [← len]
    exact check_sound good
  · intro x y hx hx'
    have e := match_sound lo x y hx hx'
    rw [hb] at e
    simpa using e.symm
  · intro x y hx hx'
    rw [← hb]
    exact (match_sound hi x y hx hx').symm

theorem basic : Link 19 24 boundary 24 0 := by
  exact of_checks (cs:=seed ++ seed) (H:=24) (base:=seed)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

end Pack
