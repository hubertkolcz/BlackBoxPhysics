-- Module STEMProofs.DDTResearch.GlobalNumericPart05, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 1280 through 1535.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_40 : chunkOK 40 = true := by decide +kernel
theorem chunk_certificate_41 : chunkOK 41 = true := by decide +kernel
theorem chunk_certificate_42 : chunkOK 42 = true := by decide +kernel
theorem chunk_certificate_43 : chunkOK 43 = true := by decide +kernel
theorem chunk_certificate_44 : chunkOK 44 = true := by decide +kernel
theorem chunk_certificate_45 : chunkOK 45 = true := by decide +kernel
theorem chunk_certificate_46 : chunkOK 46 = true := by decide +kernel
theorem chunk_certificate_47 : chunkOK 47 = true := by decide +kernel

#print axioms chunk_certificate_47

end DDT.GlobalNumeric
