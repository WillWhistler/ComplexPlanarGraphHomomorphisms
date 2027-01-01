module

public import SymPlGH.Paper.Section14PlusPlaceCupIter

/-!
# The simulation at a cup placed in a front (proof of Lemma 14.36, with Lemma 14.43)

At a node `.placeCup p a n` the expansion places the cup of the string of the node `p` of the program after the
expansion of the node `a`, at the items `c.1` of its target; the family of discs pushes the nested cups of the blocks
of that string into the disc of `a` (`Disc.insertCups`), and places the cup beside the identities of the local tensor
in the port of `a` when it is an identity. Where the disc and the local tensor in the port of `a` have the facts
`DiscInv` and typed parts, the cups act trivially on the register, and the cup of the expansion agrees as a map with
the nested cups of the blocks and with the cup of the string (`PlaceCupFacts`), the parts of the node simulate its
expansion (`nodeSimStepCI'_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

/-! ## Parts without variables agreeing on equal inputs -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **Two compressed expressions without variables agree on equal inputs**: wherever both expand from the same
word, their free expansions are alike. -/
def FreeAlikeOn (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram) (c c' : CExpr S) : Prop :=
  plusVarCount c = 0 ∧ plusVarCount c' = 0 ∧
  ∀ (u v u' v' : List (Fin n)) (e : Expr S u v) (e' : Expr S u' v') (ps ps' : List ℕ),
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → CExpr.expandVars X ws c' = some (⟨u', v', e'⟩, ps') → u = u' →
      (CodedE.free (Dt := Dt) e).Alike (CodedE.free e')

/-- **The simulation of a composite whose second arms agree on equal inputs.** -/
theorem ptSim_comp_freeOn {A : Set (PlusVarKey → Option (Fin d))} {x D C C' : CExpr S} {kx kD : List PlusVarKey}
    (hx : PTSim Dt X ws A x kx D kD) (hC : FreeAlikeOn Dt X ws C C') (cx : plusVarCount x = kx.length)
    (cD : plusVarCount D = kD.length) :
    PTSim Dt X ws A (.comp x C) (kx ++ []) (.comp D C') (kD ++ []) := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨v, ef, eg, pf, pg, hef, heg, rfl, rfl, hden⟩ := den_comp_keys Dt hT kx [] cx
  obtain ⟨v', ef', eg', pf', pg', hef', heg', rfl, rfl, hden'⟩ := den_comp_keys Dt hD kD [] cD
  obtain ⟨rfl, rfl, ha, hb⟩ := hx _ _ _ _ ef ef' pf pf' hef hef'
  obtain ⟨-, rfl, hg⟩ := hC.2.2 _ _ _ _ eg eg' pg pg' heg heg' rfl
  refine ⟨rfl, rfl, fun ρ α hα => heq_of_eq ?_, fun ρ α hne => ?_⟩
  · rw [hden, hden', keyCodesL_nil, keyCodesL_nil, eq_of_heq (ha ρ α hα)]
    have := eq_of_heq (hg ρ)
    simp only [CodedE.den, CodedE.free] at this
    rw [this]
  · rw [hden'] at hne
    have h1 : Dt.den ρ ef' (Dt.keyCodesL ρ ef' α kD pf') ≠ 0 := fun h0 => hne (by rw [h0, Matrix.mul_zero])
    obtain ⟨α', hα', hag⟩ := hb ρ α h1
    exact ⟨α', hα', fun k hk => hag k (by simpa using hk)⟩

/-- **Agreement on equal inputs passes to an expression coding into the second.** -/
theorem FreeAlikeOn.of_codesTo {C c c' : CExpr S} {k' : List PlusVarKey} (hF : FreeAlikeOn Dt X ws C c')
    (h : CodesTo Dt X ws c [] c' k') (hc : plusVarCount c = 0) (hk' : k' = []) : FreeAlikeOn Dt X ws C c := by
  subst hk'
  refine ⟨hF.1, hc, fun u v u' v' e e' ps ps' hC hc' huu => ?_⟩
  have hps' : ps' = [] := List.eq_nil_of_length_eq_zero ((plusVarCount_expandVars X ws c hc').trans hc)
  subst hps'
  have h1 := h (fun _ => none) _ _ _ (codesA_free (Dt := Dt) (fun _ => none) hc')
  obtain ⟨u₁, v₁, e₁, he₁, ha⟩ := h1.free_split
  obtain ⟨hu₁, -, -⟩ := id ha
  exact (hF.2.2 _ _ _ _ e e₁ ps [] hC he₁ (huu.trans hu₁.symm)).trans ha

end Generic

/-! ## The cup of the expansion against the cups of the family -/

/-- The cup of the node `p` of the program in the expansion, beside the identities of the two parts of a split. -/
abbrev cupTextC (p : ℕ) (c : List Item × List Item) : CExpr P.R.signature :=
  .tensor (Cat.idPorts ws (Cat.ports ws c.1)) (.tensor (.cup (Cat.flatAddr ws p, false)) (Cat.idPorts ws (Cat.ports ws c.2)))

set_option maxHeartbeats 1000000 in
/-- **The cup of the expansion beside identities agrees on equal inputs with a part without variables beside the
identities of the two parts of a front**, when the cup and the part agree as maps and the part starts from the empty
word. -/
theorem freeAlikeOn_cupText {N : CExpr P.R.signature} (p : ℕ) (c : List Item × List Item) (F : Word) (hF : Cat.Listed F)
    (hN : FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false)) N)
    (hNin : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) N = some (⟨u, v, e⟩, ps) → u = []) :
    FreeAlikeOn Dt X (Cat.plusProgram ws) (cupTextC Cat ws p c)
      (whC Cat ws (F.take (discLetters Cat ws c.1).length) (F.drop (discLetters Cat ws c.1).length) N) := by
  refine ⟨by simp [plusVarCount, plusVarCount_idPorts], by rw [plusVarCount_whC, hN.2.1], ?_⟩
  intro u v u' v' e e' ps ps' hT hD huu
  have hps : ps = [] := ps_nil_of_expand hT (by simp [plusVarCount, plusVarCount_idPorts])
  have hps' : ps' = [] := ps_nil_of_expand hD (by rw [plusVarCount_whC, hN.2.1])
  subst hps hps'
  have cT := codesA_free (Dt := Dt) (fun _ => none) hT
  have cD := codesA_free (Dt := Dt) (fun _ => none) hD
  obtain ⟨_, _, _, _, i1, z, hi1, hz, a1⟩ := cT.tensor_split (kf := []) (kg := [] ++ []) (plusVarCount_idPorts Cat ws _)
  obtain ⟨_, _, _, _, cu, i2, hcu, hi2, a2⟩ := hz.tensor_split (kf := []) (kg := []) rfl
  obtain ⟨_, _, nb, hnb, a3⟩ := cD.whC_inv Cat ws (k := []) hN.2.1
  obtain ⟨uc, vc, ec, hec, hecA⟩ := hcu.free_split
  obtain ⟨un, vn, en, hen, henA⟩ := hnb.free_split
  have huc0 : uc = [] := (cup_words Cat ws _ hec).1
  have hun0 : un = [] := hNin _ _ _ _ hen
  subst huc0 hun0
  obtain ⟨-, rfl, hval⟩ := hN.2.2 _ _ _ _ ec en [] [] hec hen
  have e1 := hi1.idPorts_alike Cat ws
  have e2 := hi2.idPorts_alike Cat ws
  have s1 : (CodedE.free (Dt := Dt) e).Alike ((CodedE.idW (portLettersX Cat ws X (Cat.ports ws c.1))).tensor
      ((CodedE.free (Dt := Dt) ec).tensor (CodedE.idW (portLettersX Cat ws X (Cat.ports ws c.2))))) :=
    (((CodedE.Alike.refl i1).tensor a2).trans a1).symm.trans (e1.tensor (hecA.symm.tensor e2))
  have s2 : ((CodedE.idW (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws
      (F.take (discLetters Cat ws c.1).length)))).tensor ((CodedE.free (Dt := Dt) en).tensor
        (CodedE.idW (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws
          (F.drop (discLetters Cat ws c.1).length)))))).Alike (CodedE.free (Dt := Dt) e') :=
    ((CodedE.Alike.refl _).tensor (henA.tensor (CodedE.Alike.refl _))).trans a3
  obtain ⟨hu1, -, -⟩ := s1
  obtain ⟨hu2, -, -⟩ := s2
  have hA : portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.take (discLetters Cat ws c.1).length)) =
      (F.take (discLetters Cat ws c.1).length).map X.letterOf := portLettersX_leaf_listed Cat ws (listedTake Cat hF _)
  have hB : portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.drop (discLetters Cat ws c.1).length)) =
      (F.drop (discLetters Cat ws c.1).length).map X.letterOf := portLettersX_leaf_listed Cat ws (listedDrop Cat hF _)
  have hsum : portLettersX Cat ws X (Cat.ports ws c.1) ++ portLettersX Cat ws X (Cat.ports ws c.2) =
      portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.take (discLetters Cat ws c.1).length)) ++
        portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.drop (discLetters Cat ws c.1).length)) := by
    have := hu1.symm.trans (huu.trans hu2.symm)
    simpa using this
  have hlenF : (discLetters Cat ws c.1).length ≤ F.length := by
    have := congrArg List.length hsum
    rw [hA, hB] at this
    simp only [List.length_append, List.length_map, portLettersX] at this
    rw [List.length_take, List.length_drop] at this
    change (discLetters Cat ws c.1).length + _ = _ at this
    omega
  have hlen : (portLettersX Cat ws X (Cat.ports ws c.1)).length =
      (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.take (discLetters Cat ws c.1).length))).length := by
    rw [hA]; simp only [portLettersX, List.length_map, List.length_take]; exact (Nat.min_eq_left hlenF).symm
  obtain ⟨hP1, hP2⟩ := List.append_inj hsum hlen
  refine (((CodedE.Alike.refl i1).tensor a2).trans a1).symm.trans ((e1.tensor (hecA.symm.tensor e2)).trans ?_)
  refine (((CodedE.alike_idW_congr hP1).tensor ((CodedE.alike_free ec en rfl rfl hval).tensor
    (CodedE.alike_idW_congr hP2)))).trans ?_
  exact ((CodedE.Alike.refl _).tensor (henA.tensor (CodedE.Alike.refl _))).trans a3

/-! ## The disc, the construction (C1) and the port -/

theorem splitItems_cat : ∀ (n : ℕ) (l : List Item) (c : List Item × List Item),
    splitItems ws n l = some c → l = c.1 ++ c.2
  | n, [], c, h => by
      unfold splitItems at h
      split_ifs at h
      cases h; rfl
  | n, it :: l, c, h => by
      unfold splitItems at h
      split_ifs at h with h0 h1
      · cases h; rfl
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.cons_append, splitItems_cat _ l q hq]

theorem Disc.plusVarCount_insertCups : ∀ (Bs : List Word) (Δ : Disc Letter (Section14Composite.Piece P)) (m : ℕ),
    plusVarCount (flatten Cat ws ((Δ.insertCups (plusKinds Cat ws) m Bs).term (plusKinds Cat ws))) =
      plusVarCount (flatten Cat ws (Δ.term (plusKinds Cat ws)))
  | [], _, _ => rfl
  | Xw :: Xs, Δ, m => by
      rw [Disc.insertCups, Disc.plusVarCount_insertCups Xs, Disc.plusVarCount_insertCup]

/-- **The identity of the input before an expression.** -/
theorem codesTo_idL_comp {c : CExpr P.R.signature} {k : List PlusVarKey} (W : Word) (hW : Cat.Listed W)
    (hin : ∀ (α : PlusVarKey → Option (Fin d)) (u v : List (Fin P.R.letters)) (x : CodedE Dt u v),
      CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) c α k x → u = W.map X.letterOf) :
    CodesTo Dt X (Cat.plusProgram ws) c k (.comp (idL Cat ws W) c) ([] ++ k) := by
  intro α u v x h
  obtain rfl := hin α u v x h
  exact (CodesA.comp (codesA_idL Cat ws α hW) h).alike (CodedE.alike_comp_idW_left x)

theorem expand_in_of_codesA {c : CExpr P.R.signature} (hc : plusVarCount c = 0)
    (hin : ∀ (α : PlusVarKey → Option (Fin d)) (u v : List (Fin P.R.letters)) (x : CodedE Dt u v),
      CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) c α [] x → u = []) :
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) c = some (⟨u, v, e⟩, ps) → u = [] := by
  intro u v e ps he
  have hps : ps = [] := ps_nil_of_expand he hc
  subst hps
  exact hin (fun _ => none) u v _ (codesA_free (Dt := Dt) (fun _ => none) he)

set_option maxHeartbeats 1000000 in
/-- **The disc with the nested cups of the blocks simulates the expansion followed by the cup.** -/
theorem ptSim_placeCup_disc (A : Set (PlusVarKey → Option (Fin d))) (hC : CupFacts Dt X (Cat.plusProgram ws))
    {x : CExpr P.R.signature} {kT kD : List PlusVarKey} {da : Disc Letter (Section14Composite.Piece P)}
    (p : ℕ) (Bs : List Word) (c : List Item × List Item) (la2 : List Item) (hsplit : la2 = c.1 ++ c.2)
    (hx : PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Disc.term (plusKinds Cat ws) da)) kD)
    (cx : plusVarCount x = kT.length) (cD : plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) da)) = kD.length)
    (hv : da.Valid (plusKinds Cat ws)) (ht : PiecesTyped Cat ws X (da.term (plusKinds Cat ws)))
    (hfront : da.front (plusKinds Cat ws) = discLetters Cat ws la2) (hgaps : GapsOK Cat ws da la2)
    (hB : BlocksOK Cat ws Bs)
    (hN : FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false)) (nestedBlocksC Cat ws Bs)) :
    PTSim Dt X (Cat.plusProgram ws) A (.comp x (cupTextC Cat ws p c)) kT
      (flatten Cat ws ((da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length Bs).term (plusKinds Cat ws)))
      kD := by
  have hp : da.Placeable (plusKinds Cat ws) (discLetters Cat ws c.1).length := hgaps c.1 c.2 hsplit
  have hpos : (discLetters Cat ws c.1).length ≤ (da.front (plusKinds Cat ws)).length := by
    rw [hfront, hsplit, discLetters_append, List.length_append]; omega
  have hF := disc_listed Cat ws hv ht
  have hW := codesTo_insertCups Cat ws hC Bs da _ kD hB hv hp hpos ht cD
  rw [cupsKeys_nil] at hW
  have hNC := codesTo_cupsAtC_nested Cat ws (Dt := Dt) (X := X) Bs (da.front (plusKinds Cat ws)) _ hB hpos hF
  rw [cupsKeys_nil] at hNC
  have hNin : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (nestedBlocksC Cat ws Bs) = some (⟨u, v, e⟩, ps) → u = [] :=
    expand_in_of_codesA Cat ws (Dt := Dt) (plusVarCount_nestedBlocksC Cat ws Bs)
      (fun α u v x h => h.nested_in Cat ws)
  have hFree := (freeAlikeOn_cupText Cat ws (Dt := Dt) p c _ hF hN hNin).of_codesTo hNC
    (plusVarCount_cupsAtC Cat ws _ _ _) (by simp [nestedKeys_nil])
  have hstep := ptSim_comp_freeOn hx hFree cx cD
  have h2 := hstep.trans_codesTo hW (by rw [Disc.plusVarCount_insertCups]; exact cD) (fun k hk => by simp [hk])
  simpa only [List.append_nil] using h2

set_option maxHeartbeats 1000000 in
/-- **The cup beside the identities of an identity in the port simulates the expansion followed by the cup.** -/
theorem ptSim_placeCup_port (A : Set (PlusVarKey → Option (Fin d))) {x : CExpr P.R.signature} {kT : List PlusVarKey}
    (p : ℕ) (c : List Item × List Item) (w : Word) (hw : Cat.Listed w)
    (hx : PTSim Dt X (Cat.plusProgram ws) A x kT (idL Cat ws w) []) (cx : plusVarCount x = kT.length)
    (hN : FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false)) (cupC Cat ws (Cat.flatW (ws.word p)))) :
    PTSim Dt X (Cat.plusProgram ws) A (.comp x (cupTextC Cat ws p c)) kT
      (cupAtC Cat ws w (discLetters Cat ws c.1).length (Cat.flatW (ws.word p))) [] := by
  have hNin : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (cupC Cat ws (Cat.flatW (ws.word p))) = some (⟨u, v, e⟩, ps) → u = [] :=
    fun u v e ps he => (cupPorts_words Cat ws _ he).1
  have hFree := freeAlikeOn_cupText Cat ws (Dt := Dt) p c w hw hN hNin
  have hstep := ptSim_comp_freeOn hx hFree cx (plusVarCount_idL Cat ws w)
  have hcod : CodesTo Dt X (Cat.plusProgram ws) (cupAtC Cat ws w (discLetters Cat ws c.1).length (Cat.flatW (ws.word p)))
      [] (.comp (idL Cat ws w) (cupAtC Cat ws w (discLetters Cat ws c.1).length (Cat.flatW (ws.word p)))) ([] ++ []) :=
    codesTo_idL_comp Cat ws w hw fun α u v y hy => by
      obtain ⟨v₁, cu, -, hcA⟩ := CodesA.cupAtC_inv Cat ws (Dt := Dt) (X := X) hw hy
      obtain ⟨hu, -, -⟩ := hcA
      rw [← hu]; simp [← List.map_append, List.take_append_drop]
  have h2 := hstep.trans_codesTo hcod (plusVarCount_cupAtC Cat ws _ _ _) (fun k hk => by simp at hk)
  simpa only [List.append_nil] using h2

/-! ## The step at a cup placed in a front -/

section Step

variable (K : RecordKit)

/-- **The facts of the fixed data at a cup of the node `p` placed in a front**, with the gaps `G`: the cups of the
expansion act trivially on the register and keep the permutation of their words; the blocks of the string of `p` and
their duals are listed, without colour wires; the cup of `p` in the expansion agrees as a map with the nested cups of
the blocks and with the cup of the string of `p`. -/
def PlaceCupFacts (p : ℕ) (G : List ℕ) : Prop :=
  CupFacts Dt X (Cat.plusProgram ws) ∧ BlocksOK Cat ws (cupBlocks Cat ws p G) ∧
    FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false)) (nestedBlocksC Cat ws (cupBlocks Cat ws p G)) ∧
    FreeOK Dt X (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false)) (cupC Cat ws (Cat.flatW (ws.word p)))

set_option maxHeartbeats 1000000 in
/-- **The step of the simulation at a cup placed in a front** (Lemma 14.36): with the facts of the fixed data at the
cup, the parts of `.placeCup p a n` in the family with seams simulate its expansion, when the earlier discs and the
local tensors in their ports have the facts `DiscInv` and typed parts. -/
theorem nodeSimStepCI'_placeCup (A : Set (PlusVarKey → Option (Fin d)))
    {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ} {cands : Bool → List Letter}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey} (i p a n : ℕ)
    (hf : PlaceCupFacts Cat ws (Dt := Dt) (X := X) p G) :
    NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.placeCup p a n) := by
  intro _ env penv envK envKP hinv hport hcount hsim
  obtain ⟨hC, hB, hN, hNc⟩ := hf
  show PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i (.placeCup p a n)) (envK a)
    (nodeParts Cat ws legD K legs G penv i (.placeCup p a n)) ⟨(envKP a).disc, (envKP a).disc, (envKP a).port⟩
  rcases hl : legs a with _ | la
  · simp only [nodeParts, hl, Option.bind]
    exact partsSim_empty Cat ws A _
  rcases hc : splitItems ws n la.2 with _ | c
  · simp only [nodeParts, hl, hc, Option.bind]
    exact partsSim_empty Cat ws A _
  have hparts : nodeParts Cat ws legD K legs G penv i (.placeCup p a n) =
      ⟨(penv a).disc.map fun da => da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length
          (cupBlocks Cat ws p G),
        (penv a).disc.map fun da => .disc (da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length
          (cupBlocks Cat ws p G)) .nil,
        (penv a).port.bind fun t => portCup Cat ws t (discLetters Cat ws c.1).length (Cat.flatW (ws.word p))⟩ := by
    simp only [nodeParts, hl, hc, Option.bind]
  rw [hparts]
  have hsplit := splitItems_cat ws n la.2 c hc
  have htext : ∀ y, Cat.nodePlus ws legT K legs env i (.placeCup p a n) = some y →
      ∃ x, env a = some x ∧ y = .comp x (cupTextC Cat ws p c) := by
    intro y hy
    rcases hxa : env a with _ | x
    · simp [PlusCatalogue.nodePlus, hxa] at hy
    · refine ⟨x, rfl, ?_⟩
      simp only [PlusCatalogue.nodePlus, hxa, hl, hc, Option.bind, Option.map, Option.some.injEq] at hy
      rw [← hy]
  have hdisc : ∀ y da, Cat.nodePlus ws legT K legs env i (.placeCup p a n) = some y → (penv a).disc = some da →
      PTSim Dt X (Cat.plusProgram ws) A y (envK a)
        (flatten Cat ws ((da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length
          (cupBlocks Cat ws p G)).term (plusKinds Cat ws))) (envKP a).disc := by
    intro y da hy hda
    obtain ⟨x, hxa, rfl⟩ := htext y hy
    obtain ⟨hv, ht, hT⟩ := hinv a da hda
    obtain ⟨hfront, hgaps⟩ := hT la.2 (by simp [hl])
    exact ptSim_placeCup_disc Cat ws A hC p _ c la.2 hsplit ((hsim a).1 x da hxa hda) ((hcount a).1 x hxa)
      ((hcount a).2.1 da hda) hv ht hfront hgaps hB hN
  refine ⟨fun y Δ hy hΔ => ?_, fun y b hy hb => ?_, fun y t' hy ht' => ?_⟩
  · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hΔ
    exact hdisc y da hy hda
  · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ptSim_body_of_disc Cat ws Dt X A y _ _ _ (hdisc y da hy hda)
  · obtain ⟨x, hxa, rfl⟩ := htext y hy
    obtain ⟨t, hpt, ht⟩ := Option.bind_eq_some_iff.mp ht'
    cases t with
    | ident w =>
        simp only [portCup, Option.some.injEq] at ht
        subst ht
        have hw : Cat.Listed w := (hport a _ hpt).2 w (by simp [Term.idents])
        have hkp : (envKP a).port = [] := by
          have := (hcount a).2.2.2.1 _ hpt
          simp only [flatten, plusVarCount_idL] at this
          exact List.eq_nil_of_length_eq_zero this.symm
        have hx := (hsim a).2.2 x _ hxa hpt
        rw [hkp] at hx ⊢
        exact ptSim_placeCup_port Cat ws A p c w hw hx ((hcount a).1 x hxa) hNc
    | atom _ => simp [portCup] at ht
    | comp _ _ => simp [portCup] at ht
    | tensor _ _ => simp [portCup] at ht

end Step

end SymPlGH.Paper.Section14Record
