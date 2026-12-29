-- Module STEMProofs.DDTResearch.GlobalNumericPart14, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 3584 through 3839.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_112 : chunkOK 112 = true := by decide +kernel
theorem chunk_certificate_113 : chunkOK 113 = true := by decide +kernel
theorem chunk_certificate_114 : chunkOK 114 = true := by decide +kernel
theorem chunk_certificate_115 : chunkOK 115 = true := by decide +kernel
theorem chunk_certificate_116 : chunkOK 116 = true := by decide +kernel
theorem chunk_certificate_117 : chunkOK 117 = true := by decide +kernel
theorem chunk_certificate_118 : chunkOK 118 = true := by decide +kernel
theorem chunk_certificate_119 : chunkOK 119 = true := by decide +kernel

#print axioms chunk_certificate_119

end DDT.GlobalNumeric
