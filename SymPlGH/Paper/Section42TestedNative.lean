module

public import SymPlGH.Decision.Even.Exist.Interval

/-!
# The tested vectors of the constructed even certificate are native

In the certificate of the even case constructed at finite type, the lists of the interval calculation are filled by
members of the native spaces `WN` of a native class `N`. The vectors that the sentence tests are then of two kinds,
both native maps of the class:

* a member of the list of the two-mark type at the names `0` (`(2, k, [], 0, 0)`): a native map from the mark leg
  `[kind k]` to `[rem 0, kind k, rem 0]` (`twoMark_native`), read on the marks;
* a contraction `D (X ⊗ Y)` of members `X`, `Y` of the lists of the one-mark types at the names `i`, `j` with a block
  `D` of the decomposition of `H_i H_j` at the name `0`: a native map from `[kind k, kind k]` to `[rem 0]`
  (`contraction_native`), read on its row `0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert

variable {sz : ELtr → ℕ}

/-- **A member of the two-mark list at the names `0` is native**: it lies in the native space from the mark leg to
the mark leg between two unit letters. -/
theorem twoMark_native {N : NClass sz} {lay : EvenLayout} {nN k : ℕ} {F : FM}
    (hF : F ∈ WN N lay nN (2, k, [], 0, 0)) : F ∈ N.N [.kind k] [.rem 0, .kind lay.mk, .rem 0] := by
  have h := wn_le_N (lay := lay) (nN := nN) (N := N) (2, k, [], 0, 0) hF
  simpa [srcK, tgtK] using h

/-- **A one-mark list member is native**: it lies in the native space from the mark leg to its name. -/
theorem oneMark_native {N : NClass sz} {lay : EvenLayout} {nN k i : ℕ} {F : FM}
    (hF : F ∈ WN N lay nN (0, k, [], i, 0)) : F ∈ N.N [.kind k] [.rem i] := by
  have h := wn_le_N (lay := lay) (nN := nN) (N := N) (0, k, [], i, 0) hF
  simpa [srcK, tgtK] using h

/-- **A contraction of two one-mark vectors through a native block at the name `0` is native**: for native `X` from
the mark leg to `H_i`, `Y` from the mark leg to `H_j` and a native block `D` from `H_i H_j` to `H_0`, the flat
product `D (X ⊗ Y)` is a native map from two mark legs to the unit letter. -/
theorem contraction_native (N : NClass sz) {k i j : ℕ} {X Y D : FM}
    (hX : X ∈ N.N [.kind k] [.rem i]) (hY : Y ∈ N.N [.kind k] [.rem j])
    (hD : D ∈ N.N [.rem i, .rem j] [.rem 0]) :
    fmul (eszL sz [.rem 0]) (eszL sz [.rem i, .rem j]) (eszL sz [.kind k, .kind k]) D
      (fkron (eszL sz [.rem i]) (eszL sz [.kind k]) (eszL sz [.rem j]) (eszL sz [.kind k]) X Y) ∈
      N.N [.kind k, .kind k] [.rem 0] :=
  N.comp (N.kron hX hY) hD

/-- **The vectors tested by the constructed certificate are native** (lists filled from the spaces `WN`): every
member of the two-mark list at the names `0` is a native map from the mark leg to the mark leg between unit letters,
and every contraction of members of the one-mark lists at names `i`, `j` with a native block at the name `0` is a
native map from two mark legs to the unit letter. -/
theorem testedVectors_native {N : NClass sz} {lay : EvenLayout} {nN : ℕ} (v : Key → ℕ → FM)
    (hv : ∀ t m, v t m ∈ WN N lay nN t) :
    (∀ m, v (2, lay.mk, [], 0, 0) m ∈ N.N [.kind lay.mk] [.rem 0, .kind lay.mk, .rem 0]) ∧
    ∀ (i j : ℕ) (D : FM), D ∈ N.N [.rem i, .rem j] [.rem 0] → ∀ m m',
      fmul (eszL sz [.rem 0]) (eszL sz [.rem i, .rem j]) (eszL sz [.kind lay.mk, .kind lay.mk]) D
        (fkron (eszL sz [.rem i]) (eszL sz [.kind lay.mk]) (eszL sz [.rem j]) (eszL sz [.kind lay.mk])
          (v (0, lay.mk, [], i, 0) m) (v (0, lay.mk, [], j, 0) m')) ∈
        N.N [.kind lay.mk, .kind lay.mk] [.rem 0] :=
  ⟨fun m => twoMark_native (hv _ m), fun _ _ _ hD m m' =>
    contraction_native N (oneMark_native (hv _ m)) (oneMark_native (hv _ m')) hD⟩

end SymPlGH.Decision.Even.Exist
