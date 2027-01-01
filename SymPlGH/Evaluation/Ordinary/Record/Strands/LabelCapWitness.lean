module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStepsProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStart
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CapWitnessData
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIsoBuild

/-!
# The data of the cap rule of the prefix witness

See Lemma 17.26 and Lemma 12.8.

* **Bounds** (`groupKeyPos_length_le`, `stepBound_le`): the key of a group of its kind has at most 17 raw positions,
  and the input of a role at most two letters, so one number bounds the classes of every step of every input.
* **The last support is the support of the record**: after all the groups the summed norm is the number of exterior
  labels times the squared record (`normSumL_last`), when the record is the value of the labelled template at every
  exterior label. The words of the prefixes are at most twice as wide as their templates (`prefix_width_le`).
* **The data of the cap rule** (`capWitnessDataL`, with the facts `capWitnessL_facts`): the bound, the common
  Mal'tsev operation of the family (`familyOp`), the steps and the start frame as programs, and the facts of the cap
  rule at every input, from the memberships of the summed norms of the prefixes through the first guarded group and of
  the trace kernels of their reduced operators in the scaled family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Overlap Strand LabelProp

/-! ## Bounds -/

section Bounds

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- There are at most as many sorted ports as letters. -/
theorem length_sortPorts_le (w : List (CompiledLetter N)) : (sortPorts w).length ≤ w.length := by
  unfold sortPorts
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- Every compiled role has at most two inputs. -/
alias input_length_le := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.input_length_le_two

/-- A guarded role has a bounded number of port letters. -/
theorem portLetters_length_le (k : CompiledRole N W) (hk : isGuardedRole k = true) :
    (portLetters ρ k).length ≤ 4 := by
  have h1 := length_sortPorts_le k.input
  have h2 := length_sortPorts_le (k.output ρ.words)
  have h3 := input_length_le k
  have h4 : (k.output ρ.words).length ≤ 2 := by
    cases k <;> simp_all [isGuardedRole, CompiledRole.output]
  simp only [portLetters, List.length_map, List.length_append]
  omega

/-- **The key of a group of its kind has at most 17 raw positions.** -/
theorem groupKeyPos_length_le (g : Group N W) (hg : GroupKind g)
    (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    (groupKeyPos ρ (stdConfig ρ.words) g st).length ≤ 17 := by
  rw [groupKeyPos_eq]
  have hU : (((st.2.2.1.drop g.posOf).take g.role.input.length).map fun r => r.2.1.2).length ≤ 2 := by
    rw [List.length_map, List.length_take]
    have := input_length_le g.role
    omega
  have hflat : ∀ l : List TagRefs, (l.flatMap refsPos).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih =>
      simp only [List.flatMap_cons, List.length_append, ih, refsPos, List.length_cons, List.length_nil]
      omega
  rw [List.length_append, hflat]
  cases g with
  | guarded pos k =>
    have hk : isPlain k = false := by cases k <;> simp_all [GroupKind, isGuardedRole, isPlain]
    rw [groupRefsL_guarded pos k hk st, List.length_cons, List.length_map, List.length_range]
    have := portLetters_length_le ρ k hg
    omega
  | plain pos k =>
    rw [groupRefsL_plain pos k st]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The input of a role has at most eight strands. -/
theorem strandLen_input_le (k : CompiledRole N W) : strandLen (sOf ρ) (k.input.map ρ.letter) ≤ 8 := by
  have hs : ∀ a, sOf ρ a ≤ 4 := fun a => by unfold sOf; split <;> omega
  have h := input_length_le k
  have key : ∀ u : List (CompiledLetter N), strandLen (sOf ρ) (u.map ρ.letter) ≤ 4 * u.length := by
    intro u
    induction u with
    | nil => simp [strandLen]
    | cons a u ih =>
      simp only [List.map_cons, strandLen_cons, List.length_cons]
      have := hs (ρ.letter a)
      omega
  have := key k.input
  omega

/-- **One number bounds the classes of every group step.** -/
theorem GroupKind.role_ne_root (g : Group N W) (hg : GroupKind g) : g.role ≠ .root := by
  cases g with
  | guarded _ k => cases k <;> simp [GroupKind, isGuardedRole, Group.role] at hg ⊢
  | plain _ k => cases k <;> simp [GroupKind, isPlain, Group.role] at hg ⊢

/-- The size of each step of the prefix witness is bounded. -/
theorem stepBound_le {D sd J : ℕ} (hD : 0 < D) (hJ : 0 < J) (hsd : 0 < sd) (g : Group N W) (hg : GroupKind g)
    (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    D ^ (groupKeyPos ρ (stdConfig ρ.words) g st).length *
        (J ^ (g.role.input.length + 1) * sd ^ strandLen (sOf ρ) (g.role.input.map ρ.letter)) ≤
      D ^ 17 * (J ^ 3 * sd ^ 8) := by
  have h1 := Nat.pow_le_pow_right hD (groupKeyPos_length_le ρ g hg st)
  have h2 := Nat.pow_le_pow_right hJ (show g.role.input.length + 1 ≤ 3 by have := input_length_le g.role; omega)
  have h3 := Nat.pow_le_pow_right hsd (strandLen_input_le ρ g.role)
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

end Bounds

/-! ## Counting the readers -/

section Reads

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- The read count of a concatenation is the sum. -/
alias readCount_appendL := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.readCount_append

/-- A list of port reads has read count its length. -/
alias readCount_ports := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.readCount_reads

/-- The reader layers of the groups are their readers. -/
theorem readCount_flatMap_groups : ∀ (groups : List (Group N W)),
    readCount (groups.flatMap (Group.layers ρ.words)) = totalReads ρ groups
  | [] => rfl
  | .plain _ _ :: rest => by
    simp only [List.flatMap_cons, readCount_appendL, readCount_flatMap_groups rest, totalReads, List.map_cons,
      List.sum_cons, groupReads, Group.layers, readCount]
  | .guarded pos k :: rest => by
    simp only [List.flatMap_cons, readCount_appendL, readCount_flatMap_groups rest, totalReads, List.map_cons,
      List.sum_cons, groupReads, Group.layers, readCount_ports, readCount, portLetters, List.length_map,
      List.length_append]
    omega

end Reads

/-! ## The operation of the family -/

section FamilyOp

variable {d : ℕ} (P : SymPlGH.Statement.Presentation d) (family : ClosedRecordFamily P)
  (hfin : (projectiveRay P.K '' family.functions (d * d)).Finite)

/-- **The common Mal'tsev operation of the scaled family.** -/
def familyOp : Fin d → Fin d → Fin d → Fin d :=
  Classical.choose (ClosedRecordFamily.exists_commonMalTsev P family.scaled
    (ClosedRecordFamily.finite_scaledFrame family hfin))

/-- The operation of a closed family is a Mal'tsev operation preserving all relations of the
    family. -/
theorem familyOp_spec : IsMalTsev (familyOp P family hfin) ∧
    ∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.scaled.functions n →
      PreservesRelation (familyOp P family hfin) (fun a => f a ≠ 0) := by
  have h := Classical.choose_spec (ClosedRecordFamily.exists_commonMalTsev P family.scaled
    (ClosedRecordFamily.finite_scaledFrame family hfin))
  exact ⟨h.1, h.2.1⟩

end FamilyOp

/-! ## The first and the last supports -/

section Ends

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} [NeZero T.letters] (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (hcov : ∀ c, ρ.coupon (roleOf c) = c) (cfg : ConfigRule N W)
  (hσ : ∀ x, σc (σc x) = x) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))

include tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov in
/-- **The word of a prefix is at most twice as wide as its template.** -/
theorem prefix_width_le (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    (hj : j < groups.length) (x : J₀) :
    strandLen (sOf ρ) ((prefixStateL ρ cfg groups j).1.map ρ.letter) ≤
      2 * (prefixTL ρ roleOf cfg groups j (d := d) (nJ := nJ)).length + 2 := by
  obtain ⟨w, w', hrA, -⟩ := run_prefix_group ρ groups hrun j groups[j] (List.getElem?_eq_getElem hj)
  obtain ⟨e, hb⟩ := buildLayers_of_run ρ [.even] w _ hrA
  have hstate : (prefixStateL ρ cfg groups j).1 = w := layersStateSL_fst_of_run ρ cfg _ _ _ _ _ w hrA
  have hr := prefixTemplate_range ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov x ([], [])
    (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
  rw [template_decorateL_prefixExpr ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups j e hb] at hr
  have hw := widthOut_le (((compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ)) (groups.take j)).map
      (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) ([], [])))) 0
  rw [hr.2, List.length_map] at hw
  rw [hstate, prefixTL]
  omega

end Ends

/-! ## The data of the cap rule -/

section Producer

open SymPlGH.Geometry

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters]
  {N : ℕ} {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (D : ℕ) [NeZero D] (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (κ : L.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x)) (hσ : ∀ x, σc (σc x) = x) (hJ : Nonempty J₀)
  -- the record is the value of the labelled template at every exterior label
  (hrec : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀),
    Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) z =
      refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
        (compiledTemplateSL ρ (stdConfig ρ.words) (sOf ρ) (couponLLc ρ roleOf (d := D) (nJ := nJ))
          (readerLLc ρ roleOf (d := D) (nJ := nJ)) (compiledGroupsOf hN ρ.words collect (code G))))
  -- the summed norms of the prefixes through the first guarded group and the trace kernels belong to the scaled family
  (hn : ∀ G j, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) < j →
    (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G)) j z) ∈
        family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G))))
  (hk : ∀ G (j : ℕ) (w : List (CompiledLetter N))
    (e : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
    firstGuard (compiledGroupsOf hN ρ.words collect (code G)) < j →
    buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap
      (Group.layers ρ.words)) = some ⟨w, e⟩ →
    ∀ Lw U R : List (Fin Tb.letters), w.map ρ.letter = Lw ++ (U ++ R) →
    (fun u : Fin (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.castAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ e) 0 0) Lw U R) *
      redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.natAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ e) 0 0) Lw U R)).trace) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))))
  -- a group of every input is guarded
  (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
    (compiledGroupsOf hN ρ.words collect (code G)).length)

include hJ in
/-- The step bound is positive. -/
theorem stepRBound_pos : 0 < D ^ 17 * (Fintype.card J₀ ^ 3 * sd ^ 8) := by
  have : 0 < Fintype.card J₀ := @Fintype.card_pos J₀ _ hJ
  have := NeZero.pos D
  have := NeZero.pos sd
  positivity

end Producer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
