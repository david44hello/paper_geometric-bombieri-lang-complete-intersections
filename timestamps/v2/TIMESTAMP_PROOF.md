# Cryptographic Timestamp Proof — paper_geometric-bombieri-lang-complete-intersections (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_geometric-bombieri-lang-complete-intersections (v2)`
- **Proof Package Generated:** `2026-12-23 10:16:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f283b2c37fdaae35c0696623e3fcf63be08b0cf69a20911549455c641401b73f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:16:07 UTC** (signed by DigiCert, serial `0xAC9479925F867FE9287AB7390E815A7D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:16 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `geometric_bombieri_lang_v2_frozen.pdf` | 660,010 | `fdbabfaec98092a016519b48e884d32bf1ee523f4451ba0dcc2f4831cee2ede5` |
| `geometric_bombieri_lang_v2.tex` | 71,759 | `ae9735ebac0b3bd6f3c9267fae278b6a1644fbbba0842fc96a7eb3450236d1bc` |
| `geometric_bombieri_lang_v2_source.zip` | 142,914 | `63d542fe257991820d964b2424a11b157e8287bee57a854510bd3f7d60865123` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f283b2c37fdaae35c0696623e3fcf63be08b0cf69a20911549455c641401b73f`) at **`2026-12-23 10:16:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `geometric_bombieri_lang_v2_frozen.pdf.tsr` certifies `geometric_bombieri_lang_v2_frozen.pdf` (SHA-256 `fdbabfaec98092a016519b48e884d32bf1ee523f4451ba0dcc2f4831cee2ede5`) at **`2026-12-23 10:16:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f283b2c37fdaae35c0696623e3fcf63be08b0cf69a20911549455c641401b73f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `geometric_bombieri_lang_v2_frozen.pdf.ots` certifies `geometric_bombieri_lang_v2_frozen.pdf` (SHA-256 `fdbabfaec98092a016519b48e884d32bf1ee523f4451ba0dcc2f4831cee2ede5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560763
- **GitHub:** https://github.com/david44hello/paper_geometric-bombieri-lang-complete-intersections/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560763`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_geometric-bombieri-lang-complete-intersections/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_geometric-bombieri-lang-complete-intersections`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_geometric-bombieri-lang-complete-intersections (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `geometric_bombieri_lang_v2_frozen.pdf` and `geometric_bombieri_lang_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
