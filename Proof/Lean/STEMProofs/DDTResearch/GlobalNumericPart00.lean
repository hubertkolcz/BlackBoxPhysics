-- Module STEMProofs.DDTResearch.GlobalNumericPart00, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 0 through 255.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_0 : chunkOK 0 = true := by decide +kernel
theorem chunk_certificate_1 : chunkOK 1 = true := by decide +kernel
theorem chunk_certificate_2 : chunkOK 2 = true := by decide +kernel
theorem chunk_certificate_3 : chunkOK 3 = true := by decide +kernel
theorem chunk_certificate_4 : chunkOK 4 = true := by decide +kernel
theorem chunk_certificate_5 : chunkOK 5 = true := by decide +kernel
theorem chunk_certificate_6 : chunkOK 6 = true := by decide +kernel
theorem chunk_certificate_7 : chunkOK 7 = true := by decide +kernel

#print axioms chunk_certificate_7

end DDT.GlobalNumeric
