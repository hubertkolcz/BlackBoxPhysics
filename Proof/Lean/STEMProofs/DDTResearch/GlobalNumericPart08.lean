-- Module STEMProofs.DDTResearch.GlobalNumericPart08, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 2048 through 2303.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_64 : chunkOK 64 = true := by decide +kernel
theorem chunk_certificate_65 : chunkOK 65 = true := by decide +kernel
theorem chunk_certificate_66 : chunkOK 66 = true := by decide +kernel
theorem chunk_certificate_67 : chunkOK 67 = true := by decide +kernel
theorem chunk_certificate_68 : chunkOK 68 = true := by decide +kernel
theorem chunk_certificate_69 : chunkOK 69 = true := by decide +kernel
theorem chunk_certificate_70 : chunkOK 70 = true := by decide +kernel
theorem chunk_certificate_71 : chunkOK 71 = true := by decide +kernel

#print axioms chunk_certificate_71

end DDT.GlobalNumeric
