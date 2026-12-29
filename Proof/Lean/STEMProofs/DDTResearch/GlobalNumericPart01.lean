-- Module STEMProofs.DDTResearch.GlobalNumericPart01, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 256 through 511.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_8 : chunkOK 8 = true := by decide +kernel
theorem chunk_certificate_9 : chunkOK 9 = true := by decide +kernel
theorem chunk_certificate_10 : chunkOK 10 = true := by decide +kernel
theorem chunk_certificate_11 : chunkOK 11 = true := by decide +kernel
theorem chunk_certificate_12 : chunkOK 12 = true := by decide +kernel
theorem chunk_certificate_13 : chunkOK 13 = true := by decide +kernel
theorem chunk_certificate_14 : chunkOK 14 = true := by decide +kernel
theorem chunk_certificate_15 : chunkOK 15 = true := by decide +kernel

#print axioms chunk_certificate_15

end DDT.GlobalNumeric
