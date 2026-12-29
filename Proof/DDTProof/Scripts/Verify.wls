base = DirectoryName[DirectoryName[$InputFileName]];
Get[FileNameJoin[{base, "Kernel", "DDTProof.wl"}]];
report = DDTProof`VerifyDDTCertificate[];
Print["CERTIFICATE_CHECKS_PASSED = ", report["CertificateChecksPassed"]];
Print["FULL_NATIVE_FORMAL_PROOF_VERIFIED = ", report["FullNativeFormalProofVerified"]];
Print["Full mathematical proof: ", FileNameJoin[{base, "Proof", "Proof-EN.html"}]];
Quit[If[TrueQ[report["CertificateChecksPassed"]], 0, 1]];
