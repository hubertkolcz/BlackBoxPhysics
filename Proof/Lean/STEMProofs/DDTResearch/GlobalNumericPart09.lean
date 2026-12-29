-- Module STEMProofs.DDTResearch.GlobalNumericPart09, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 2304 through 2559.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_72 : chunkOK 72 = true := by decide +kernel
theorem chunk_certificate_73 : chunkOK 73 = true := by decide +kernel
theorem chunk_certificate_74 : chunkOK 74 = true := by decide +kernel
theorem chunk_certificate_75 : chunkOK 75 = true := by decide +kernel
theorem chunk_certificate_76 : chunkOK 76 = true := by decide +kernel
theorem chunk_certificate_77 : chunkOK 77 = true := by decide +kernel
theorem chunk_certificate_78 : chunkOK 78 = true := by decide +kernel
theorem chunk_certificate_79 : chunkOK 79 = true := by decide +kernel

#print axioms chunk_certificate_79

end DDT.GlobalNumeric
