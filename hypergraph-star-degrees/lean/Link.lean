import Derivative
import Quartic

open Polynomial
namespace Spine

theorem quartic_eval (t : ℤ) (x : ℝ) :
    aeval x ((quartic t).map (Int.castRingHom ℚ)) = P5 t x := by
  simp [quartic, P5, map_ofNat]
  ring

theorem quartic_critical (t : ℤ) (x : ℝ) (h : (t:ℝ)+3*x ≠ 0) :
    HasDerivAt (fun y => N5 t y / ((t:ℝ)+3*y)^5)
      (15*t*aeval x ((quartic t).map (Int.castRingHom ℚ)) / ((t:ℝ)+3*x)^6) x := by
  rw [quartic_eval]
  convert derivative5 t x h using 1
  norm_num
end Spine
