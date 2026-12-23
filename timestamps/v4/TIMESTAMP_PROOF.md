# Cryptographic Timestamp Proof — paper_smale-1981-mean-value-rate (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_smale-1981-mean-value-rate (v4)`
- **Proof Package Generated:** `2026-12-23 02:27:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `900f94c452b6b988a897b2fab415423931d231b02a09a6b66725a4727665a50a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:27:10 UTC** (signed by DigiCert, serial `0xC65FB9A39FBC3856A0501DC26557F617`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:27 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf` | 500,704 | `d2e644b2f7b883f87f74b42d49a9f54553d05f70644feb592990d13909a2f198` |
| `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4.tex` | 8,015 | `bf16666287665a67fd9f0f6fadbe79c2ca15f90c01f9305160d4279223c90417` |
| `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_source.zip` | 52,612 | `3fcf15e15cb7b52eb0bc8a9f9a87cd73b11a66f9d9d567dd390519970b0d962c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `900f94c452b6b988a897b2fab415423931d231b02a09a6b66725a4727665a50a`) at **`2026-12-23 02:27:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf.tsr` certifies `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf` (SHA-256 `d2e644b2f7b883f87f74b42d49a9f54553d05f70644feb592990d13909a2f198`) at **`2026-12-23 02:27:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `900f94c452b6b988a897b2fab415423931d231b02a09a6b66725a4727665a50a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf.ots` certifies `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf` (SHA-256 `d2e644b2f7b883f87f74b42d49a9f54553d05f70644feb592990d13909a2f198`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549380
- **GitHub:** https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549380`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_smale-1981-mean-value-rate`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_smale-1981-mean-value-rate (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf` and `Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
