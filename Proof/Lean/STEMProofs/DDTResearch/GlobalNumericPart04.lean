-- Module STEMProofs.DDTResearch.GlobalNumericPart04, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 1024 through 1279.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_32 : chunkOK 32 = true := by decide +kernel
theorem chunk_certificate_33 : chunkOK 33 = true := by decide +kernel
theorem chunk_certificate_34 : chunkOK 34 = true := by decide +kernel
theorem chunk_certificate_35 : chunkOK 35 = true := by decide +kernel
theorem chunk_certificate_36 : chunkOK 36 = true := by decide +kernel
theorem chunk_certificate_37 : chunkOK 37 = true := by decide +kernel
theorem chunk_certificate_38 : chunkOK 38 = true := by decide +kernel
theorem chunk_certificate_39 : chunkOK 39 = true := by decide +kernel

#print axioms chunk_certificate_39

end DDT.GlobalNumeric
