# verified-hv-mem
A modular, architecture-independent memory management library for Rust hypervisors, designed for reuse and formal verification with Verus.

From `memory/`, run the proof with Verus
`0.2026.06.07.cd03505` and the host checks with Rust 1.95.0.

```sh
verus --triggers-mode silent src/lib.rs
cargo test --locked
```

The proof starts at `src/lib.rs` and covers the memory crate's module tree.
Its trust assumptions include the allocator's ghost state, physical
page-table allocation and deallocation, and raw page-table accesses.

The [host integration tests](tests/) exercise frame allocation and recovery,
page-table translations, region insertion and removal, and zone creation and
cleanup. Cargo runs them against the library with real host-backed frames.
