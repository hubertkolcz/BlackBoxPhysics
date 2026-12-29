-- Module STEMProofs.DDTResearch.GlobalPolicyPart04, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace DDT.GlobalPolicyNumeric
theorem chunk_certificate_32 : chunkOK 32 = true := by decide +kernel
theorem chunk_certificate_33 : chunkOK 33 = true := by decide +kernel
theorem chunk_certificate_34 : chunkOK 34 = true := by decide +kernel
theorem chunk_certificate_35 : chunkOK 35 = true := by decide +kernel
theorem chunk_certificate_36 : chunkOK 36 = true := by decide +kernel
theorem chunk_certificate_37 : chunkOK 37 = true := by decide +kernel
theorem chunk_certificate_38 : chunkOK 38 = true := by decide +kernel
theorem chunk_certificate_39 : chunkOK 39 = true := by decide +kernel
#print axioms chunk_certificate_39
end DDT.GlobalPolicyNumeric
