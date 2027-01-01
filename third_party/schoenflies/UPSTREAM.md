# Schoenflies

This directory records the Apache 2.0 Schoenflies library from
https://github.com/alonamaloh/schoenflies-lean at commit
`5a3d032a7410437291bcc5cf0a737292401915e6`. The original source headers and
license are retained. Adapted files carry a modification notice. The sources
provide the ambient Jordan–Schoenflies theorem used to extend the
charged-curve boundary charts across their filled discs and collars.

`import-order.txt` lists the complete local import closure of
`Schoenflies.UnconditionalSchoenflies`. The `lean-4.35.patch` gives the source
changes for the current toolchain. It unfolds the real interval
reparametrization explicitly in Subarc, uses the current domain-restriction API
in InitialPair and Endgame, and renames the older cycle-based bridge predicate
in Graph/Cycle to avoid the new Mathlib declaration.
