-- Module STEMProofs.DDTResearch.GlobalNumericPart10, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 2560 through 2815.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_80 : chunkOK 80 = true := by decide +kernel
theorem chunk_certificate_81 : chunkOK 81 = true := by decide +kernel
theorem chunk_certificate_82 : chunkOK 82 = true := by decide +kernel
theorem chunk_certificate_83 : chunkOK 83 = true := by decide +kernel
theorem chunk_certificate_84 : chunkOK 84 = true := by decide +kernel
theorem chunk_certificate_85 : chunkOK 85 = true := by decide +kernel
theorem chunk_certificate_86 : chunkOK 86 = true := by decide +kernel
theorem chunk_certificate_87 : chunkOK 87 = true := by decide +kernel

#print axioms chunk_certificate_87

end DDT.GlobalNumeric
