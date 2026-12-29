-- Module STEMProofs.DDTResearch.GlobalNumericPart06, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 1536 through 1791.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_48 : chunkOK 48 = true := by decide +kernel
theorem chunk_certificate_49 : chunkOK 49 = true := by decide +kernel
theorem chunk_certificate_50 : chunkOK 50 = true := by decide +kernel
theorem chunk_certificate_51 : chunkOK 51 = true := by decide +kernel
theorem chunk_certificate_52 : chunkOK 52 = true := by decide +kernel
theorem chunk_certificate_53 : chunkOK 53 = true := by decide +kernel
theorem chunk_certificate_54 : chunkOK 54 = true := by decide +kernel
theorem chunk_certificate_55 : chunkOK 55 = true := by decide +kernel

#print axioms chunk_certificate_55

end DDT.GlobalNumeric
