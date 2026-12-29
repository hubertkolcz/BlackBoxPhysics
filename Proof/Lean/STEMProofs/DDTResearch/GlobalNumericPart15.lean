-- Module STEMProofs.DDTResearch.GlobalNumericPart15, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 3840 through 4095.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_120 : chunkOK 120 = true := by decide +kernel
theorem chunk_certificate_121 : chunkOK 121 = true := by decide +kernel
theorem chunk_certificate_122 : chunkOK 122 = true := by decide +kernel
theorem chunk_certificate_123 : chunkOK 123 = true := by decide +kernel
theorem chunk_certificate_124 : chunkOK 124 = true := by decide +kernel
theorem chunk_certificate_125 : chunkOK 125 = true := by decide +kernel
theorem chunk_certificate_126 : chunkOK 126 = true := by decide +kernel
theorem chunk_certificate_127 : chunkOK 127 = true := by decide +kernel

#print axioms chunk_certificate_127

end DDT.GlobalNumeric
