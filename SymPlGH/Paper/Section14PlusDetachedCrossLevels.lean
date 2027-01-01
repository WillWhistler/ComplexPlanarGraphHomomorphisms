module

public import SymPlGH.Paper.Section14PlusDetachedCrossHist
public import SymPlGH.Paper.Section14PlusDetachedSimCrossing
public import SymPlGH.Paper.Section14RecordPlusEvalSitesAlign
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14PlusDiscNodeWrapListed

/-!
# The levels of the wraps of a string crossing the branch, written out (Section 14.10, Lemma 14.47)

After cups placed later, the disc of a crossing of the branch is, level by level, a wrap by a block of the string round
the next level, with cups at the two ends of every level (`DetWrapsB`). Written out, the cups at the ends are blank
parts with as many target letters as letters in their fronts (`EndWrap.insAgreeD`, `EndWrap.tgtD`); the wrap reads its
disc inside at the right lift past the dual of its block (`crossWrap_posInner`), has the top label of the disc inside
there (`crossWrap_top`), and its target is its block, the target of the disc inside and the dual of its block
(`crossWrap_tgt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐈𝐧" => inPC T P.X 𝐖
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

/-- **The cups at the ends of a disc agree with it**: the disc with the cups has the inputs, the output, the variables,
the top labels and the source moves of the disc. -/
theorem EndWrap.insAgreeD (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X 𝐖 (𝐅 C))
    (he : Blank T P.X 𝐖 (flatten Cat ws (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {t : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp t)
    (hbF : BendsListed Cat (F.term 𝐊)) :
    InsAgree T code act P.X 𝐖 (𝐅 G) (𝐅 F) := by
  induction hw with
  | refl => exact InsAgree.refl _
  | @left F Wp s p C _ hC ih =>
      have ih := ih (bendsListed_endL hbF).2
      have hb := hcupB C hC (bendsListed_endL hbF).1
      exact ih.trans ((InsAgree.unitR hact hone he.1 he.2.1 he.2.2.1 he.2.2.2).trans
        (InsAgree.unitL hact hone hb.1 hb.2.1 hb.2.2.1 hb.2.2.2))
  | @right F Wp s p C _ hC ih =>
      have ih := ih (bendsListed_endR hbF).2
      have hb := (hcupB C hC (bendsListed_endR hbF).1).tensor he
      exact ih.trans (InsAgree.unitR hact hone hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)

private theorem lookup_lt' {α : Type} {xs : List α} {i : ℕ} {z : ℕ × ℕ} {fst : α → ℕ × ℕ}
    (h : (xs.map fst)[i]? = some z) : i < xs.length := by
  have := (List.getElem?_eq_some_iff.mp h).1
  simpa using this

/-- **The target letters of a disc inside cups at its ends** are those of the disc with the cups, at the moved places. -/
theorem EndWrap.tgtD (hlen : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length)
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {t : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp t)
    (hbF : BendsListed Cat (F.term 𝐊)) :
    ∀ oF k z, ((runTgt 𝐖 (𝐅 G) (compressedBase (𝐅 F) Wp oF)).map Prod.fst)[k]? = some z →
      ((runTgt 𝐖 (𝐅 F) oF).map Prod.fst)[t k]? = some z := by
  induction hw with
  | refl => intro oF k z h; simpa [compressedBase] using h
  | @left F Wp s p C _ hC ih =>
      intro oF k z h
      have hlC := hlen C hC (bendsListed_endL hbF).1
      have h' := ih (bendsListed_endL hbF).2 (oF + leafCount (𝐅 C)) k z (by simpa [Disc.term, Body.term, flatten, compressedBase] using h)
      have hk := lookup_lt' h'
      change ((runTgt 𝐖 (.tensor (𝐅 C) (.tensor (𝐅 F) (flatten Cat ws (.ident [])))) oF).map Prod.fst)[
        (C.front 𝐊).length + s k]? = some z
      simp only [runTgt, List.map_append]
      rw [List.getElem?_append_right (by simp [hlC]), List.length_map, hlC, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simpa using hk)]
      exact h'
  | @right F Wp s p C _ hC ih =>
      intro oF k z h
      have h' := ih (bendsListed_endR hbF).2 oF k z (by simpa [Disc.term, Body.term, flatten, compressedBase] using h)
      have hk := lookup_lt' h'
      change ((runTgt 𝐖 (.tensor (𝐅 F) (.tensor (𝐅 C) (flatten Cat ws (.ident [])))) oF).map Prod.fst)[s k]? = some z
      simp only [runTgt, List.map_append]
      rw [List.getElem?_append_left (by simpa using hk)]
      exact h'

variable {s : Bool} {q : ℕ × Bool}

local notation "𝐗" => Cat.pws ws [q]
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s))
local notation "𝐜𝐮" => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws 𝐗)
local notation "𝐜𝐡" => flatten Cat ws (chiTerm Cat ws s [q])
local notation "𝐢₁" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐗)
local notation "𝐢₂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐗))

theorem chiTerm_varKinds : CExpr.varKinds 𝐜𝐡 = [] := by
  simp [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece, crossDualExpr, CExpr.varKinds,
    PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.crossLeft,
    PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1]

/-- **The disc inside a wrap**, at the right lift past the dual of the block. -/
theorem crossWrap_posInner {ρ : H} {c : CExpr P.R.signature} {b : Disc Letter (Section14Composite.Piece P)}
    {o i vb : ℕ} {l : H} (h : PosAtL 𝐎 ρ c (𝐅 (crossWrap Cat ws s [q] b)) o i vb l) :
    ∃ i', PosAtL 𝐎 ρ c (𝐅 b) (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + leafCount 𝐢₁)
      i' vb (permLift (𝐎 𝐢₂) l) := by
  rw [detFlatten_crossWrap] at h
  have h2 := h.compR.compR.tens_r.tens_l
  simp only [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, chiTerm_varKinds, List.append_nil,
    List.length_nil, Nat.add_zero] at h2
  exact ⟨_, h2⟩

local notation "𝐰𝐗" => wordPerm T.σ (List.map P.X.letterOf 𝐗)

theorem idPorts_in_out (ps : List (ℕ × Bool)) : 𝐈𝐧 (Cat.idPorts ws ps) = 𝐎 (Cat.idPorts ws ps) := by
  unfold inPC outPC
  rw [(rot_idPorts_letters Cat ws ps).1, (rot_idPorts_letters Cat ws ps).2]

theorem crossWrap_varKinds (b : Disc Letter (Section14Composite.Piece P)) :
    CExpr.varKinds (𝐅 (crossWrap Cat ws s [q] b)) = CExpr.varKinds (𝐅 b) := by
  rw [detFlatten_crossWrap]
  simp [CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, chiTerm_varKinds]

theorem crossWrap_nVars (b : Disc Letter (Section14Composite.Piece P)) :
    nVars (𝐅 (crossWrap Cat ws s [q] b)) = nVars (𝐅 b) := by
  simp only [nVars, crossWrap_varKinds]

theorem crossWrap_inLen (b : Disc Letter (Section14Composite.Piece P)) :
    inLen 𝐖 (𝐅 (crossWrap Cat ws s [q] b)) = 3 := by
  rw [← length_runSrc 𝐖 _ 0, detFlatten_crossWrap]
  simp only [runSrc, runSrc_cupPorts, List.length_append, detIds_src_length (detListed_detPort s)]
  simp [detPort]

/-- **The output of a wrap**: that of its disc inside, conjugated by the block. -/
theorem crossWrap_out (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hX : Cat.Listed 𝐗) (b : Disc Letter (Section14Composite.Piece P)) :
    𝐎 (𝐅 (crossWrap Cat ws s [q] b)) = 𝐰𝐗⁻¹ * 𝐎 (𝐅 b) * 𝐰𝐗 := by
  rw [detFlatten_crossWrap, outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, rotOut_D T P.X hσ hX,
    rotOut_id T P.X hX]

theorem crossWrap_lift (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hX : Cat.Listed 𝐗) (l : H) : permLift (𝐎 𝐢₂) l = 𝐰𝐗 * l := by
  rw [rotOut_D T P.X hσ hX]; simp [permLift]

/-- **The top label of a wrap** is that of its disc inside at the right lift past the dual of the block. -/
theorem crossWrap_top (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hX : Cat.Listed 𝐗) (b : Disc Letter (Section14Composite.Piece P)) (y : List (Fin d)) (l : H) :
    topCL code act 𝐈𝐧 𝐎 (𝐅 (crossWrap Cat ws s [q] b)) y l =
      topCL code act 𝐈𝐧 𝐎 (𝐅 b) (y.take (nVars (𝐅 b))) (𝐰𝐗 * l) := by
  have h0 : OccFree (CExpr.tensor 𝐢₀ 𝐜𝐮) = true := Occless.occFree ⟨occless_idPorts Cat ws _, occless_cupPorts Cat ws _⟩
  have h1 : OccFree (CExpr.tensor 𝐜𝐡 𝐢₂) = true := by
    simp [OccFree, chiTerm_occFree, (occless_idPorts Cat ws _).occFree]
  rw [detFlatten_crossWrap, topCL_comp_free_left code act 𝐈𝐧 𝐎 hact _ _ h0,
    topCL_comp_free_left code act 𝐈𝐧 𝐎 hact _ _ h1,
    topCL_tensor_free_left code act 𝐈𝐧 𝐎 hone hact _ _ (occless_idPorts Cat ws _).occFree (idPorts_in_out _),
    topCL_tensor_free_right code act 𝐈𝐧 𝐎 hact _ _ (occless_idPorts Cat ws _).occFree, crossWrap_lift hσ hX]
  simp [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts, chiTerm_varKinds]

/-- **The target of a wrap**: its block, the target of the disc inside, the dual of its block. -/
theorem crossWrap_runTgt (b : Disc Letter (Section14Composite.Piece P)) (o : ℕ) :
    runTgt 𝐖 (𝐅 (crossWrap Cat ws s [q] b)) o =
      runTgt 𝐖 𝐢₁ (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂)) ++
        (runTgt 𝐖 (𝐅 b) (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + leafCount 𝐢₁) ++
          runTgt 𝐖 𝐢₂ (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + leafCount 𝐢₁ +
            leafCount (𝐅 b))) := by
  rw [detFlatten_crossWrap]
  simp only [runTgt, Nat.add_assoc]

theorem crossWrap_subI (b : Disc Letter (Section14Composite.Piece P)) :
    compressedSub (𝐅 (crossWrap Cat ws s [q] b)) [Step.compR, Step.compR, Step.tens_r, Step.tens_l] = some (𝐅 b) := by
  rw [detFlatten_crossWrap]; simp [compressedSub]

theorem crossWrap_baseI (b : Disc Letter (Section14Composite.Piece P)) (o : ℕ) :
    compressedBase (𝐅 (crossWrap Cat ws s [q] b)) [Step.compR, Step.compR, Step.tens_r, Step.tens_l] o =
      o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + leafCount 𝐢₁ := by
  rw [detFlatten_crossWrap]; simp [compressedBase, Nat.add_assoc]

theorem leafCount_detPortIds : leafCount 𝐢₀ = 3 := by
  simp [detPort, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]

theorem crossWrap_leftOff (r : ℕ × Bool) (hr : q = blockPort Cat ws r) :
    3 + wrapLeftOff Cat ws s r = leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) := by
  subst hr
  simp only [wrapLeftOff, leafCount, leafCount_detPortIds, dualStr_eq, blockPort]
  omega

theorem crossWrap_tgt_left (hX : Cat.Listed 𝐗) (b : Disc Letter (Section14Composite.Piece P)) (o : ℕ) {j : ℕ}
    (hj : j < 𝐗.length) :
    ((runTgt 𝐖 (𝐅 (crossWrap Cat ws s [q] b)) o).map Prod.fst)[j]? =
      some (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + j, 0) := by
  rw [crossWrap_runTgt, List.map_append, List.getElem?_append_left (by simp [detIds_listed_length hX]; exact hj),
    detIds_tgt_at 𝐗 hX _ j hj]

theorem crossWrap_tgt_mid (hX : Cat.Listed 𝐗) (b : Disc Letter (Section14Composite.Piece P)) (o k : ℕ) {z : ℕ × ℕ}
    (h : ((runTgt 𝐖 (𝐅 b) (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) +
      leafCount 𝐢₁)).map Prod.fst)[k]? = some z) :
    ((runTgt 𝐖 (𝐅 (crossWrap Cat ws s [q] b)) o).map Prod.fst)[𝐗.length + k]? = some z := by
  have hk : k < (runTgt 𝐖 (𝐅 b) (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) +
      leafCount 𝐢₁)).length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  rw [crossWrap_runTgt, List.map_append, List.getElem?_append_right (by simp [detIds_listed_length hX]),
    List.length_map, detIds_listed_length hX, Nat.add_sub_cancel_left, List.map_append,
    List.getElem?_append_left (by simpa using hk)]
  exact h

theorem crossWrap_tgt_right (hX : Cat.Listed 𝐗) (b : Disc Letter (Section14Composite.Piece P)) (o : ℕ) {j : ℕ}
    (hj : j < 𝐗.length) (hb : (runTgt 𝐖 (𝐅 b) (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) +
      leafCount 𝐢₁)).length = (b.front 𝐊).length) :
    ((runTgt 𝐖 (𝐅 (crossWrap Cat ws s [q] b)) o).map Prod.fst)[𝐗.length + (b.front 𝐊).length + j]? =
      some (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + leafCount 𝐢₁ + leafCount (𝐅 b) + j,
        0) := by
  have hXd : Cat.Listed (dualStr 𝐊 𝐗) := by
    rw [dualStr_eq]; exact PlusCatalogue.listed_dual.mpr hX
  rw [crossWrap_runTgt, List.map_append, List.getElem?_append_right (by simp [detIds_listed_length hX]; omega),
    List.length_map, detIds_listed_length hX, List.map_append,
    List.getElem?_append_right (by simp [hb]; omega), List.length_map, hb,
    show 𝐗.length + (b.front 𝐊).length + j - 𝐗.length - (b.front 𝐊).length = j by omega,
    detIds_tgt_at _ hXd _ j (by rw [dualStr_length]; exact hj)]

theorem crossWrap_inLetters (hX : Cat.Listed 𝐗) : inLettersC P.X 𝐖 𝐢₁ = 𝐗.map P.X.letterOf := by
  rw [(rot_idPorts_letters Cat ws _).1, pws_leafPorts _ hX]

/-- **The move of the arm of the left identity of a wrap**, written with the top label and the output of the disc
inside. -/
theorem crossWrap_armMove (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hact : ∀ t, act t 1 = 1) (hX : Cat.Listed 𝐗) (b : Disc Letter (Section14Composite.Piece P)) (l : H)
    (y : List (Fin d)) (vb j : ℕ) :
    armMove T code act 𝐈𝐧 𝐎 P.X 𝐖 𝐢₁ (.tensor (𝐅 b) 𝐢₂) l y
        (vb + nVars (CExpr.tensor 𝐢₀ 𝐜𝐮) + nVars (CExpr.tensor 𝐜𝐡 𝐢₂)) j =
      moveAtOpt (topCL code act 𝐈𝐧 𝐎 (𝐅 b) ((y.drop vb).take (nVars (𝐅 b))) (𝐰𝐗 * l))
        (T.word (𝐗.map P.X.letterOf) (𝐰𝐗⁻¹ * (𝐎 (𝐅 b))⁻¹ * 𝐰𝐗 * l))[j]? := by
  unfold armMove
  rw [topCL_tensor_free_right code act 𝐈𝐧 𝐎 hact _ _ (occless_idPorts Cat ws _).occFree, crossWrap_lift hσ hX,
    crossWrap_inLetters hX]
  have hi : 𝐈𝐧 𝐢₁ = 𝐰𝐗 := by rw [inPC, crossWrap_inLetters hX]
  have hv : nVars (CExpr.tensor (𝐅 b) 𝐢₂) = nVars (𝐅 b) := by
    simp [nVars, CExpr.varKinds, varKinds_idPorts]
  have hv0 : nVars (CExpr.tensor 𝐢₀ 𝐜𝐮) = 0 := by simp [nVars, CExpr.varKinds, varKinds_idPorts, varKinds_cupPorts]
  have hv1 : nVars (CExpr.tensor 𝐜𝐡 𝐢₂) = 0 := by simp [nVars, CExpr.varKinds, varKinds_idPorts, chiTerm_varKinds]
  have hv2 : nVars 𝐢₁ = 0 := by simp [nVars, varKinds_idPorts]
  rw [hi, hv, hv0, hv1, hv2, outPC_tensor, rotOut_D T P.X hσ hX, List.take_take, min_self]
  simp only [Nat.add_zero, permLift, mul_inv_rev, inv_inv, mul_assoc]

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

section Positions

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The string of the blocks of a string crossing the branch. -/
def blocksW (rs : List (ℕ × Bool)) : Word := Cat.pws ws (rs.map (blockPort Cat ws))

theorem blocksW_cons (r : ℕ × Bool) (rs : List (ℕ × Bool)) :
    blocksW Cat ws (r :: rs) = Cat.pws ws [blockPort Cat ws r] ++ blocksW Cat ws rs := by
  simp [blocksW, PlusCatalogue.pws]

theorem blockLens_cons (r : ℕ × Bool) (rs : List (ℕ × Bool)) :
    blockLens Cat ws (r :: rs) = (Cat.pws ws [blockPort Cat ws r]).length :: blockLens Cat ws rs := rfl

theorem crossWraps_front_length (s : Bool) (D : Disc Letter (Section14Composite.Piece P)) :
    ∀ rs : List (ℕ × Bool), ((crossWraps Cat ws s rs D).front (plusKinds Cat ws)).length =
      2 * (blocksW Cat ws rs).length + (D.front (plusKinds Cat ws)).length
  | [] => by simp [crossWraps, blocksW, PlusCatalogue.pws]
  | r :: rs => by
      rw [crossWraps_cons, blocksW_cons]
      have := crossWraps_front_length s D rs
      simp only [crossWrap, Disc.front, List.length_append, len_dualStr] at this ⊢
      omega

/-- **The letter of the cup of the wrap of its block** of the letter `u` of a string crossing the branch, in the
written-out disc `f` after cups placed later (levels at the paths `Ws`), its first leaf `oF`. -/
def crossCupP (rs : List (ℕ × Bool)) (Ws : List (List Step)) (f : CExpr P.R.signature) (oF u : ℕ) : ℕ × ℕ :=
  (compressedBase f (levelPath Ws (lensSplit (blockLens Cat ws rs) u).1) oF + 3 +
    2 * (lensSplit (blockLens Cat ws rs) u).2, 0)

/-- **The letter of the left identity of the wrap of its block** of the letter `u` of a string crossing the branch. -/
def crossLeftP (s : Bool) (rs : List (ℕ × Bool)) (Ws : List (List Step)) (f : CExpr P.R.signature) (oF u : ℕ) :
    ℕ × ℕ :=
  (compressedBase f (levelPath Ws (lensSplit (blockLens Cat ws rs) u).1) oF + 3 +
    wrapLeftOff Cat ws s (rs.getD (lensSplit (blockLens Cat ws rs) u).1 (0, false)) +
    (lensSplit (blockLens Cat ws rs) u).2, 0)

variable {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)

/-- **The move of the letter `u` of a string `Qw` crossing the branch** on its way into the subtree, the disc of the
subtree written out as `Fc` with its variables from `vb`, the crossing read at the right lift `l`. -/
def crossMove (Qw : Word) (Fc : CExpr P.R.signature) (y : List (Fin d)) (vb : ℕ) (l : H) (u : ℕ) : ℕ ≃ ℕ :=
  moveAtOpt (topCL code act (inPC T P.X (Cat.plusProgram ws)) (outPC T P.X (Cat.plusProgram ws)) Fc
      ((y.drop vb).take (nVars Fc)) (wordPerm T.σ (Qw.map P.X.letterOf) * l))
    (T.word (Qw.map P.X.letterOf) ((wordPerm T.σ (Qw.map P.X.letterOf))⁻¹ *
      (outPC T P.X (Cat.plusProgram ws) Fc)⁻¹ * wordPerm T.σ (Qw.map P.X.letterOf) * l))[u]?

theorem crossMove_tail (X Q : Word) (Fc : CExpr P.R.signature) (y : List (Fin d)) (vb : ℕ) (l : H) (u : ℕ) :
    crossMove Cat ws T code act (X ++ Q) Fc y vb l (X.length + u) =
      crossMove Cat ws T code act Q Fc y vb (wordPerm T.σ (X.map P.X.letterOf) * l) u := by
  unfold crossMove
  simp only [List.map_append, wordPerm_append, LiftedLetters.word_append]
  rw [List.getElem?_append_right (by simp [LiftedLetters.length_word])]
  simp only [LiftedLetters.length_word, List.length_map, Nat.add_sub_cancel_left]
  congr 2
  · simp [mul_assoc]
  · congr 1; group

theorem crossMove_head (X Q : Word) (Fc : CExpr P.R.signature) (y : List (Fin d)) (vb : ℕ) (l : H) {u : ℕ}
    (hu : u < X.length) :
    crossMove Cat ws T code act (X ++ Q) Fc y vb l u =
      moveAtOpt (topCL code act (inPC T P.X (Cat.plusProgram ws)) (outPC T P.X (Cat.plusProgram ws)) Fc
          ((y.drop vb).take (nVars Fc)) (wordPerm T.σ (Q.map P.X.letterOf) * (wordPerm T.σ (X.map P.X.letterOf) * l)))
        (T.word (X.map P.X.letterOf) ((wordPerm T.σ (X.map P.X.letterOf))⁻¹ *
          ((wordPerm T.σ (Q.map P.X.letterOf))⁻¹ * outPC T P.X (Cat.plusProgram ws) Fc *
            wordPerm T.σ (Q.map P.X.letterOf))⁻¹ * wordPerm T.σ (X.map P.X.letterOf) * l))[u]? := by
  unfold crossMove
  simp only [List.map_append, wordPerm_append, LiftedLetters.word_append]
  rw [List.getElem?_append_left (by simpa [LiftedLetters.length_word] using hu)]
  congr 2
  · simp [mul_assoc]
  · congr 1; group

end Positions

end SymPlGH.Paper.Section14Record
