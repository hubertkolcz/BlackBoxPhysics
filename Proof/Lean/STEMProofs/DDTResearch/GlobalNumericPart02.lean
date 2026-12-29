-- Module STEMProofs.DDTResearch.GlobalNumericPart02, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 512 through 767.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_16 : chunkOK 16 = true := by decide +kernel
theorem chunk_certificate_17 : chunkOK 17 = true := by decide +kernel
theorem chunk_certificate_18 : chunkOK 18 = true := by decide +kernel
theorem chunk_certificate_19 : chunkOK 19 = true := by decide +kernel
theorem chunk_certificate_20 : chunkOK 20 = true := by decide +kernel
theorem chunk_certificate_21 : chunkOK 21 = true := by decide +kernel
theorem chunk_certificate_22 : chunkOK 22 = true := by decide +kernel
theorem chunk_certificate_23 : chunkOK 23 = true := by decide +kernel

#print axioms chunk_certificate_23

end DDT.GlobalNumeric
