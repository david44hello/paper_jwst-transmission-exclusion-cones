# Cryptographic Timestamp Proof — paper_jwst-transmission-exclusion-cones (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_jwst-transmission-exclusion-cones (v4)`
- **Proof Package Generated:** `2026-12-24 03:10:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `95ba8abcfd3ddcd183476620eb64d2f85ed0fa8ff3e1cc6455af044064075892`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:10:18 UTC** (signed by DigiCert, serial `0x1B55C8ED4E9EB439F66DA2E76FE54A94`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `jwst_transmission_exclusion_cones_v4.pdf` | 664,811 | `c0c15ede93fe76bd64fd15823af827c1c728f697ad47ea9047ba97d98bd12ec0` |
| `jwst_transmission_exclusion_cones_v4.tex` | 126,639 | `38b2bbe0998e4dd6506edd96129c4bc78d9daffd8ec87094ba4faa7b915143fa` |
| `jwst_transmission_exclusion_cones_v4_source.zip` | 133,076 | `0ef6bfcb1b0853ff1b0d71eed34219a8122560cb53bdaab6aded4f2573502faa` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `95ba8abcfd3ddcd183476620eb64d2f85ed0fa8ff3e1cc6455af044064075892`) at **`2026-12-24 03:10:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `jwst_transmission_exclusion_cones_v4.pdf.tsr` certifies `jwst_transmission_exclusion_cones_v4.pdf` (SHA-256 `c0c15ede93fe76bd64fd15823af827c1c728f697ad47ea9047ba97d98bd12ec0`) at **`2026-12-24 03:10:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `95ba8abcfd3ddcd183476620eb64d2f85ed0fa8ff3e1cc6455af044064075892`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `jwst_transmission_exclusion_cones_v4.pdf.ots` certifies `jwst_transmission_exclusion_cones_v4.pdf` (SHA-256 `c0c15ede93fe76bd64fd15823af827c1c728f697ad47ea9047ba97d98bd12ec0`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25586303
- **GitHub:** https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25586303`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_jwst-transmission-exclusion-cones`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_jwst-transmission-exclusion-cones (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `jwst_transmission_exclusion_cones_v4.pdf` and `jwst_transmission_exclusion_cones_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
