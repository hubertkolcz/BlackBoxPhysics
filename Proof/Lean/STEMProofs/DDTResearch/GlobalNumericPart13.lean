-- Module STEMProofs.DDTResearch.GlobalNumericPart13, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 3328 through 3583.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_104 : chunkOK 104 = true := by decide +kernel
theorem chunk_certificate_105 : chunkOK 105 = true := by decide +kernel
theorem chunk_certificate_106 : chunkOK 106 = true := by decide +kernel
theorem chunk_certificate_107 : chunkOK 107 = true := by decide +kernel
theorem chunk_certificate_108 : chunkOK 108 = true := by decide +kernel
theorem chunk_certificate_109 : chunkOK 109 = true := by decide +kernel
theorem chunk_certificate_110 : chunkOK 110 = true := by decide +kernel
theorem chunk_certificate_111 : chunkOK 111 = true := by decide +kernel

#print axioms chunk_certificate_111

end DDT.GlobalNumeric
