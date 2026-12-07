import Bounded_Hindman.Reduction
import Bounded_Hindman.DTwoBounding
import Bounded_Hindman.DTwoFormulations
import Bounded_Hindman.StableRamsey
import Bounded_Hindman.StableRamseyEquiv

namespace BoundedHindman

variable {M : Type*} [ExpArith M] {S : Set (Set M)}

theorem modelsSRTTwo_of_modelsDTwo (hRCA : ModelsRCA0 M S)
    (hD : ModelsDTwo M S) : ModelsSRTTwo M S :=
  modelsSRTTwo_of_modelsDTwo_of_modelsBSigmaTwo hRCA hD
    (modelsBSigmaTwo_of_modelsDTwo hRCA hD)

theorem modelsDTwo_iff_modelsSRTTwo (hRCA : ModelsRCA0 M S) :
    ModelsDTwo M S ↔ ModelsSRTTwo M S :=
  ⟨modelsSRTTwo_of_modelsDTwo hRCA, modelsDTwo_of_modelsSRTTwo⟩

theorem modelsBSigmaTwo_and_modelsSRTTwo_of_modelsHTTwo
    (hRCA : ModelsRCA0 M S) (hHT : ModelsHTTwo M S) :
    ModelsBSigma 2 M S ∧ ModelsSRTTwo M S := by
  have hD := modelsDTwo_of_modelsHTTwo hRCA hHT
  have hB : ModelsBSigma 2 M S := modelsBSigmaTwo_of_modelsDTwo hRCA hD
  exact ⟨hB, modelsSRTTwo_of_modelsDTwo_of_modelsBSigmaTwo hRCA hD hB⟩

theorem modelsBSigmaTwo_of_modelsHTTwo
    (hRCA : ModelsRCA0 M S) (hHT : ModelsHTTwo M S) : ModelsBSigma 2 M S :=
  (modelsBSigmaTwo_and_modelsSRTTwo_of_modelsHTTwo hRCA hHT).1

theorem modelsSRTTwo_of_modelsHTTwo
    (hRCA : ModelsRCA0 M S) (hHT : ModelsHTTwo M S) : ModelsSRTTwo M S :=
  (modelsBSigmaTwo_and_modelsSRTTwo_of_modelsHTTwo hRCA hHT).2

end BoundedHindman
