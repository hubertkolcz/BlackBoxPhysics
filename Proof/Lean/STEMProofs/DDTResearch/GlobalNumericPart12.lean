-- Module STEMProofs.DDTResearch.GlobalNumericPart12, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 3072 through 3327.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_96 : chunkOK 96 = true := by decide +kernel
theorem chunk_certificate_97 : chunkOK 97 = true := by decide +kernel
theorem chunk_certificate_98 : chunkOK 98 = true := by decide +kernel
theorem chunk_certificate_99 : chunkOK 99 = true := by decide +kernel
theorem chunk_certificate_100 : chunkOK 100 = true := by decide +kernel
theorem chunk_certificate_101 : chunkOK 101 = true := by decide +kernel
theorem chunk_certificate_102 : chunkOK 102 = true := by decide +kernel
theorem chunk_certificate_103 : chunkOK 103 = true := by decide +kernel

#print axioms chunk_certificate_103

end DDT.GlobalNumeric
