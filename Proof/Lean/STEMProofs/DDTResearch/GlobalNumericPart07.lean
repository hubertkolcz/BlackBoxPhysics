-- Module STEMProofs.DDTResearch.GlobalNumericPart07, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 1792 through 2047.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_56 : chunkOK 56 = true := by decide +kernel
theorem chunk_certificate_57 : chunkOK 57 = true := by decide +kernel
theorem chunk_certificate_58 : chunkOK 58 = true := by decide +kernel
theorem chunk_certificate_59 : chunkOK 59 = true := by decide +kernel
theorem chunk_certificate_60 : chunkOK 60 = true := by decide +kernel
theorem chunk_certificate_61 : chunkOK 61 = true := by decide +kernel
theorem chunk_certificate_62 : chunkOK 62 = true := by decide +kernel
theorem chunk_certificate_63 : chunkOK 63 = true := by decide +kernel

#print axioms chunk_certificate_63

end DDT.GlobalNumeric
