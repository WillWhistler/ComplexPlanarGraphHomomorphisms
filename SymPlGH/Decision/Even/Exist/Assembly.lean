module

public import SymPlGH.Decision.Even.Exist.Holds
public import SymPlGH.Decision.Even.Exist.Headers
public import SymPlGH.Decision.Even.Exist.MoreAll

/-!
# An even certificate from its data

The existence half of Theorem 42.2, in which the actual tree spaces supply the lists of the sentence. The
shape of an even certificate (`EvenParts.shape`) carries, after its headers, the further identities that `moreQ`
requires of it. It passes the even checks and its augmented sentence holds (`EvenParts.evenValid_holds`) when its
integer data pass the checks of the layout and of the cyclic datum, and its matrices satisfy:

* the word laws and the interval laws of a native class (`WordLaws`, `IntervalLaws`), with the reference `ℂ`;
* the laws of the roles (`RolesLaws`) at every assignment that agrees with the matrices on the old slots and holds
  the literals: these are the assignments `fillA` of the closure lists of the interval calculation.

The further identities of the roles then hold by the converses of their laws (`moreQ_ids_of_laws`), those of
`U_i = 0` by the interval laws, and the headers trivially.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even SymPlGH.Decision.Even.Cert
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

namespace EvenParts

variable (D : EvenParts) {c : SheetCode} {d : CycCode} {L : List ℝ} {A : ℕ → FM} {sz : ELtr → ℕ}
  {N : NClass sz} {nN : ℕ}

/-- **An even certificate from its data** (Theorem 42.2, existence): the shape of the parts passes the even checks with
the further identities `moreQ`, and its augmented sentence holds, when the integer data pass the checks of the layout
and of the cyclic datum, the matrices satisfy the word and interval laws of a native class with the reference
`ℂ`, and the laws of the roles hold at every assignment agreeing with the matrices on the old slots. -/
theorem evenValid_holds (hhdr : 8 ≤ D.hdr.length) (hcore : evenCore D.shape₀ D.lay = true)
    (hcc : cycB (some d) D.lay = true)
    (hb : ∀ k, Boxed ((D.shape moreQ c (some d)).rows k) ((D.shape moreQ c (some d)).cols k) (A k))
    (hl : (D.shape moreQ c (some d)).Lits L A)
    (hI : IntervalLaws (D.shape moreQ c (some d)) D.lay A N nN)
    (hw : WordLaws (D.shape moreQ c (some d)) A N nN)
    (hgen : ∀ g ∈ D.catGens, g.2.2 < D.mats.length)
    (hs : ScalarRef (D.shape moreQ c (some d)) A)
    (hact : ∀ c' ≤ D.dims.length, (D.shape moreQ c (some d)).actLIdx c' 0 < D.mats.length ∧
      (D.shape moreQ c (some d)).actRIdx c' 0 < D.mats.length)
    (hroles : ∀ M : ℕ → FM, (∀ k < D.mats.length,
      (evenAug (D.shape moreQ c (some d)) D.lay).mat M k = (D.shape moreQ c (some d)).mat A k) →
      (evenAug (D.shape moreQ c (some d)) D.lay).Lits L M → RolesLaws (D.shape moreQ c (some d)) D.lay M d) :
    evenValid moreQ c (some d) (D.shape moreQ c (some d)) = true ∧
      ((evenAug (D.shape moreQ c (some d)) (layOf (D.shape moreQ c (some d)))).compileV []).Holds
        (SymPlGH.Decision.RealTest.envOf L) := by
  have hm : HeadersOnly (D.hdr.length + 1) moreQ := headersOnly_moreQ (by omega)
  refine ⟨D.evenValid_shape hm hcore hcc, ?_⟩
  rw [D.layOf_shape]
  refine holds_of_laws L hb hl hI hw hgen hs hact rfl rfl rfl ?_
  intro v a hv e he
  rcases List.mem_append.1 he with he | he
  · simp only [heads, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨n, -, rfl⟩
    · exact pairHolds_headerPair _ _ _
    · exact pairHolds_headerPair _ _ _
  · rw [← D.more_shape hm] at he
    have hagree : ∀ k < D.mats.length, (evenAug (D.shape moreQ c (some d)) D.lay).mat (fillA (D.shape moreQ c (some d))
        D.lay A v a) k = (D.shape moreQ c (some d)).mat A k := fun k hk => aug_mat_fill_old hk
    have hlM := fillA_lits (lay := D.lay) (v := v) (a := a) hl
    exact moreQ_ids_of_laws hlM c d (hroles _ hagree hlM) (uzeroIds_of_intervalLaws hI v a hv) e he

/-- **The matrices of the certificate from its data** (Theorem 42.2, existence): under the hypotheses of
`evenValid_holds`, the layout of the shape is that of the parts, and the augmented sentence has a witness at the filled
matrices, with lists in the native spaces `WN`. -/
theorem evenValid_witness (hhdr : 8 ≤ D.hdr.length) (hcore : evenCore D.shape₀ D.lay = true)
    (hcc : cycB (some d) D.lay = true)
    (hb : ∀ k, Boxed ((D.shape moreQ c (some d)).rows k) ((D.shape moreQ c (some d)).cols k) (A k))
    (hl : (D.shape moreQ c (some d)).Lits L A)
    (hI : IntervalLaws (D.shape moreQ c (some d)) D.lay A N nN)
    (hw : WordLaws (D.shape moreQ c (some d)) A N nN)
    (hgen : ∀ g ∈ D.catGens, g.2.2 < D.mats.length)
    (hs : ScalarRef (D.shape moreQ c (some d)) A)
    (hact : ∀ c' ≤ D.dims.length, (D.shape moreQ c (some d)).actLIdx c' 0 < D.mats.length ∧
      (D.shape moreQ c (some d)).actRIdx c' 0 < D.mats.length)
    (hroles : ∀ M : ℕ → FM, (∀ k < D.mats.length,
      (evenAug (D.shape moreQ c (some d)) D.lay).mat M k = (D.shape moreQ c (some d)).mat A k) →
      (evenAug (D.shape moreQ c (some d)) D.lay).Lits L M → RolesLaws (D.shape moreQ c (some d)) D.lay M d) :
    layOf (D.shape moreQ c (some d)) = D.lay ∧
      EvenWitness (D.shape moreQ c (some d)) D.lay L A N nN := by
  have hm : HeadersOnly (D.hdr.length + 1) moreQ := headersOnly_moreQ (by omega)
  refine ⟨D.layOf_shape, ?_⟩
  refine witness_of_laws L hb hl hI hw hgen hs hact rfl rfl rfl ?_
  intro v a hv e he
  rcases List.mem_append.1 he with he | he
  · simp only [heads, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨n, -, rfl⟩
    · exact pairHolds_headerPair _ _ _
    · exact pairHolds_headerPair _ _ _
  · rw [← D.more_shape hm] at he
    have hagree : ∀ k < D.mats.length, (evenAug (D.shape moreQ c (some d)) D.lay).mat (fillA (D.shape moreQ c (some d))
        D.lay A v a) k = (D.shape moreQ c (some d)).mat A k := fun k hk => aug_mat_fill_old hk
    have hlM := fillA_lits (lay := D.lay) (v := v) (a := a) hl
    exact moreQ_ids_of_laws hlM c d (hroles _ hagree hlM) (uzeroIds_of_intervalLaws hI v a hv) e he

end EvenParts

end SymPlGH.Decision.Even.Exist
