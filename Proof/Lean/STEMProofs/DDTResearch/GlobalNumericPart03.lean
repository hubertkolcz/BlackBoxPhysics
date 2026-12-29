-- Module STEMProofs.DDTResearch.GlobalNumericPart03, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalNumericData

/- Kernel integer checks for nodes 768 through 1023.
Input SHA256: b1ea54d53c85dd1de1edb0969660dfed5cf74a182cc793635961e1724a076bdc
This part alone does not cover all nodes or assert global optimality.
-/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace DDT.GlobalNumeric

theorem chunk_certificate_24 : chunkOK 24 = true := by decide +kernel
theorem chunk_certificate_25 : chunkOK 25 = true := by decide +kernel
theorem chunk_certificate_26 : chunkOK 26 = true := by decide +kernel
theorem chunk_certificate_27 : chunkOK 27 = true := by decide +kernel
theorem chunk_certificate_28 : chunkOK 28 = true := by decide +kernel
theorem chunk_certificate_29 : chunkOK 29 = true := by decide +kernel
theorem chunk_certificate_30 : chunkOK 30 = true := by decide +kernel
theorem chunk_certificate_31 : chunkOK 31 = true := by decide +kernel

#print axioms chunk_certificate_31

end DDT.GlobalNumeric
