import Bounded_Hindman.JointReturn
import Bounded_Hindman.Doubling

namespace BoundedHindman

open ExpArith

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem modelsHTTwo_of_modelsACA0 (hACA : ModelsACA0 M S) : ModelsHTTwo M S := by
  intro c hc
  classical
  by_contra hNo
  obtain ⟨sys⟩ := Direct.exists_signed_source_system hACA c hc hNo
  obtain ⟨z, hz, hjoint⟩ := sys.exists_joint_returns ExpArith.two_pos Direct.binary_width
  have hEven := ordinary_solution_of_joint hACA (Direct.evenWord hACA c hc) z
    (sys.coherent z hz) hjoint
  have hcolor : (Direct.evenWord hACA c hc).toBool = fun x ↦ c (2 * x) :=
    funext (fun x ↦ CodedWord.toBool_ofBool hACA _ _ x)
  rw [hcolor] at hEven
  exact hNo (ordinary_solution_of_even hACA c hEven)

end BoundedHindman
