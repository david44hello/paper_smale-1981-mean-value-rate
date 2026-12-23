# Cryptographic Timestamp Proof — paper_smale-1981-mean-value-rate (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_smale-1981-mean-value-rate (expanded-v3)`
- **Proof Package Generated:** `2026-12-23 02:54:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dde5fc53d1842906c76b029fe1ba85a8e882d210a5addaf16235ec77340da2f7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:54:50 UTC** (signed by DigiCert, serial `0x03698FB360C38C68282AB9944AF90A33`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf` | 836,479 | `8204171fed1a22f95c6e2268410901db46cdd5e719a4d93886d97d9c32ddb9fd` |
| `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3.tex` | 349,783 | `55c5be0aac2e69a8b8967a5bc53f04a0957ea0db48a55ec092708409bb2055c6` |
| `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_source.zip` | 96,726 | `319fb3eb7f9b3e1f153a5382c666be348657d6fc93ff520f1c3ecdb7589e3858` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dde5fc53d1842906c76b029fe1ba85a8e882d210a5addaf16235ec77340da2f7`) at **`2026-12-23 02:54:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf.tsr` certifies `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf` (SHA-256 `8204171fed1a22f95c6e2268410901db46cdd5e719a4d93886d97d9c32ddb9fd`) at **`2026-12-23 02:54:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dde5fc53d1842906c76b029fe1ba85a8e882d210a5addaf16235ec77340da2f7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf.ots` certifies `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf` (SHA-256 `8204171fed1a22f95c6e2268410901db46cdd5e719a4d93886d97d9c32ddb9fd`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549696
- **GitHub:** https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/expanded-v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549696`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/expanded-v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_smale-1981-mean-value-rate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf` and `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
