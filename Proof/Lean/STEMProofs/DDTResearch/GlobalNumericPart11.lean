-- Module STEMProofs.DDTResearch.GlobalNumericPart11, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 2816 through 3071.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_88 : chunkOK 88 = true := by decide +kernel
theorem chunk_certificate_89 : chunkOK 89 = true := by decide +kernel
theorem chunk_certificate_90 : chunkOK 90 = true := by decide +kernel
theorem chunk_certificate_91 : chunkOK 91 = true := by decide +kernel
theorem chunk_certificate_92 : chunkOK 92 = true := by decide +kernel
theorem chunk_certificate_93 : chunkOK 93 = true := by decide +kernel
theorem chunk_certificate_94 : chunkOK 94 = true := by decide +kernel
theorem chunk_certificate_95 : chunkOK 95 = true := by decide +kernel

#print axioms chunk_certificate_95

end DDT.GlobalNumeric
