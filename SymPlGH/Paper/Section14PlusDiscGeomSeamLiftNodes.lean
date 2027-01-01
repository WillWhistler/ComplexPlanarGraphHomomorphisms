module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamLiftRot
public import SymPlGH.Paper.Section14PlusDiscGeomSeamCover

/-!
# The entries of the discs with seams are those of the discs, moved (Lemma 14.36)

Where the parts of every node with the seams are related to those without by seams over wraps (`Record.SeamPartsRel`),
the entries of the disc with seams of a node are those of its disc, each moved to the disc with seams by `liftPos`
(`Record.wrapEs'_lift`); so are the keys (`Record.wrapKeys'_eq_map`).

* `Record.wrapEs_body_shape`: an entry of the construction (C1) of a node lies in one of its discs;
* `Record.wrapEs'_lift`: the entries, node by node;
* `Record.wrapKeys'_eq_map`: the keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

theorem tensRs_add : ∀ m n : ℕ, tensRs (m + n) = tensRs m ++ tensRs n
  | 0, n => by simp [tensRs]
  | m + 1, n => by
      rw [show m + 1 + n = (m + n) + 1 by omega]
      simp [tensRs, tensRs_add m n]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The nodes whose parts are those of a disc, where defined. -/
def nodeDiscShaped : ENode → Prop
  | .juxt _ _ => False
  | .mtensor _ _ => False
  | .scalar _ _ => False
  | .ident _ => False
  | _ => True

/-- The construction (C1) of the parts of a node begins with a disc, where defined. -/
def BodyD (np : NodeParts P) : Prop := ∀ b, np.body = some b → ∃ d rr, b = .disc d rr

theorem bodyD_discParts (d : Disc Letter (Piece P)) : BodyD (discParts d) := by
  intro b hb; simp only [discParts, Option.some.injEq] at hb; exact ⟨d, .nil, hb.symm⟩

theorem bodyD_none : BodyD (⟨none, none, none⟩ : NodeParts P) := by
  intro b hb; simp at hb

theorem bodyD_compParts (ws : WordProgram) (na nm : NodeParts P) : BodyD (compParts Cat ws na nm) := by
  unfold compParts
  split
  · split_ifs
    · exact bodyD_discParts _
    · exact bodyD_none
  · exact bodyD_none

theorem bodyD_regroupParts (ws : WordProgram) (na nb : NodeParts P) (T : Option (List Item)) :
    BodyD (regroupParts Cat ws na nb T) := by
  unfold regroupParts
  split
  · split_ifs
    · exact bodyD_discParts _
    · exact bodyD_compParts Cat ws _ _
  · exact bodyD_compParts Cat ws _ _

theorem nodeParts_bodyD (ws : WordProgram) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (env : ℕ → NodeParts P) (i : ℕ) (E : ENode) (hE : nodeDiscShaped E) :
    BodyD (nodeParts Cat ws leg K legs G env i E) := by
  cases E <;> simp only [nodeDiscShaped] at hE <;> simp only [nodeParts] <;>
    (repeat' split) <;>
    first
    | exact bodyD_discParts _
    | exact bodyD_none
    | exact bodyD_compParts Cat ws _ _
    | exact bodyD_regroupParts Cat ws _ _ _
    | (intro b hb; simp only [localParts, Option.some.injEq] at hb; exact ⟨_, _, hb.symm⟩)
    | (intro b hb; simp only [Option.some.injEq] at hb; exact ⟨_, _, hb.symm⟩)
    | (intro b hb; simp only [Option.map_eq_some_iff] at hb; obtain ⟨_, _, rfl⟩ := hb; exact ⟨_, _, rfl⟩)

/-- The entries of the construction (C1) of a node lie in its first disc. -/
def SndL (pr : List GeomEntry × List GeomEntry) : Prop := ∀ x ∈ pr.2, ∃ rr, x.1 = Step.tens_l :: rr

theorem sndL_disc (E : List GeomEntry) : SndL (E, prefE [Step.tens_l] E) := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨y.1, rfl⟩

theorem sndL_nil : SndL (([], []) : List GeomEntry × List GeomEntry) := by
  intro x hx; simp at hx

theorem wrapEs_sndL (i o : ℕ) (hE : ∀ E, r.exprs[i]? = some E → nodeDiscShaped E) :
    SndL (Record.wrapEs Cat K r leg i o) := by
  rw [Record.wrapEs]
  split
  · rename_i hi
    have h := hE _ (List.getElem?_eq_getElem hi)
    generalize r.exprs[i] = E at h
    cases E <;> simp only [nodeDiscShaped] at h <;> simp only [] <;>
      (repeat' split) <;> first | exact sndL_disc _ | exact sndL_nil
  · exact sndL_nil

theorem envParts_body {i a : ℕ} {b : Body Letter (Piece P)} (h : (Record.envParts Cat K r leg i a).body = some b) :
    a < i ∧ (Record.partsAt Cat leg K r a).body = some b := by
  unfold Record.envParts at h
  by_cases ha : a < i
  · simp only [ha, ↓reduceIte] at h; exact ⟨ha, h⟩
  · simp [ha] at h

theorem juxt_shape {ba bb : Body Letter (Piece P)} {A B : List GeomEntry}
    (hA : ∀ x ∈ A, ∃ k < ba.items.length, ∃ rr, x.1 = tensRs k ++ Step.tens_l :: rr)
    (hB : ∀ x ∈ B, ∃ k < bb.items.length, ∃ rr, x.1 = tensRs k ++ Step.tens_l :: rr) :
    ∀ x ∈ A ++ prefE (tensRs ba.items.length) B,
      ∃ k < (ba.append bb).items.length, ∃ rr, x.1 = tensRs k ++ Step.tens_l :: rr := by
  intro x hx
  rw [length_items_append]
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, hk, rr, h⟩ := hA x hx
    exact ⟨k, by omega, rr, h⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rr, h⟩ := hB y hy
    exact ⟨ba.items.length + k, by omega, rr, by rw [h, tensRs_add, List.append_assoc]⟩

/-- **An entry of the construction (C1) of a node lies in one of its discs**: its position begins with the steps to
one of its items. -/
theorem Record.wrapEs_body_shape : ∀ i o (b : Body Letter (Piece P)), (Record.partsAt Cat leg K r i).body = some b →
    ∀ x ∈ (Record.wrapEs Cat K r leg i o).2, ∃ k < b.items.length, ∃ rr, x.1 = tensRs k ++ Step.tens_l :: rr := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o b hb x hx
  by_cases hi : i < r.exprs.length
  swap
  · rw [partsAt_of_ge Cat K r leg (Nat.le_of_not_lt hi)] at hb
    simp at hb
  by_cases hsh : nodeDiscShaped r.exprs[i]
  · rw [partsAt_eq Cat leg K r i hi] at hb
    obtain ⟨d, rr, rfl⟩ := nodeParts_bodyD Cat K leg _ _ _ _ _ _ hsh b hb
    obtain ⟨rr', h⟩ := wrapEs_sndL Cat K r leg i o (fun E hE => by
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hE; exact hE ▸ hsh) x hx
    exact ⟨0, by simp [Body.items], rr', by simp [tensRs, h]⟩
  rw [partsAt_eq Cat leg K r i hi] at hb
  have henv : (fun j => if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩) =
      Record.envParts Cat K r leg i := rfl
  rw [henv] at hb
  rw [Record.wrapEs, dif_pos hi] at hx
  simp only [dite_eq_ite] at hx
  generalize r.exprs[i] = E at hb hx hsh
  cases E
  case ident p =>
    simp at hx
  case juxt a b' =>
    simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb
    obtain ⟨ha, hba'⟩ := envParts_body Cat K r leg hba
    obtain ⟨hb', hbb'⟩ := envParts_body Cat K r leg hbb
    simp only [hba, Option.map_some, Option.getD_some, ha, hb', ↓reduceIte] at hx
    exact juxt_shape (ih a ha _ ba hba') (ih b' hb' _ bb hbb') x hx
  case mtensor a b' =>
    simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := hb
    obtain ⟨ha, hba'⟩ := envParts_body Cat K r leg hba
    obtain ⟨hb', hbb'⟩ := envParts_body Cat K r leg hbb
    simp only [hba, Option.map_some, Option.getD_some, ha, hb', ↓reduceIte] at hx
    exact juxt_shape (ih a ha _ ba hba') (ih b' hb' _ bb hbb') x hx
  case scalar c a =>
    simp only [nodeParts] at hb
    obtain ⟨ha, hba⟩ := envParts_body Cat K r leg hb
    simp only [ha, ↓reduceIte] at hx
    exact ih a ha _ b hba x hx
  all_goals simp [nodeDiscShaped] at hsh

/-! ## The entries, node by node -/

/-- **The entries of two parts are related by moving positions**: those of the discs by `liftPos`, those of the
constructions (C1) by `liftPosB`, where both are defined. -/
def LiftConj (np' np : NodeParts P) (pr' pr : List GeomEntry × List GeomEntry) : Prop :=
  (∀ Δ' Δ, np'.disc = some Δ' → np.disc = some Δ → pr'.1 = liftE Δ Δ' pr.1) ∧
    (∀ b' b, np'.body = some b' → np.body = some b → pr'.2 = liftEB b b' pr.2)

theorem liftConj_none_left (np : NodeParts P) (pr' pr : List GeomEntry × List GeomEntry) :
    LiftConj ⟨none, none, none⟩ np pr' pr :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem liftConj_none_right (np' : NodeParts P) (pr' pr : List GeomEntry × List GeomEntry) :
    LiftConj np' ⟨none, none, none⟩ pr' pr :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

theorem liftConj_nil (np' np : NodeParts P) : LiftConj np' np ([], []) ([], []) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The parts of two discs**: the entries of the construction (C1) follow from those of the discs. -/
theorem liftConj_discParts {Δ'₀ Δ₀ : Disc Letter (Piece P)} {E' E : List GeomEntry} (h : E' = liftE Δ₀ Δ'₀ E) :
    LiftConj (discParts Δ'₀) (discParts Δ₀) (E', prefE [Step.tens_l] E') (E, prefE [Step.tens_l] E) := by
  refine ⟨fun Δ' Δ h1 h2 => ?_, fun b' b h1 h2 => ?_⟩
  · simp only [discParts, Option.some.injEq] at h1 h2
    subst h1 h2
    exact h
  · simp only [discParts, Option.some.injEq] at h1 h2
    subst h1 h2
    rw [h]
    exact (liftEB_prefE (b := .disc Δ₀ .nil) (b' := .disc Δ'₀ .nil) (δ := Δ₀) (δ' := Δ'₀) (pre := [Step.tens_l])
      (pre' := [Step.tens_l]) (fun q => by simp [liftPosB]) E).symm

theorem liftConj_self (np : NodeParts P) (pr : List GeomEntry × List GeomEntry) : LiftConj np np pr pr := by
  refine ⟨fun Δ' Δ h1 h2 => ?_, fun b' b h1 h2 => ?_⟩
  · rw [h1] at h2; cases h2; exact (liftE_refl _ _).symm
  · rw [h1] at h2; cases h2; simp [liftEB, liftPosB_refl]

/-- The parts of two nodes that are those of a disc, with any local tensor in their ports. -/
theorem liftConj_discLike {np' np : NodeParts P} {Δ'₀ Δ₀ : Disc Letter (Piece P)} (hd' : np'.disc = some Δ'₀)
    (hb' : np'.body = some (.disc Δ'₀ .nil)) (hd : np.disc = some Δ₀) (hb : np.body = some (.disc Δ₀ .nil))
    {E' E : List GeomEntry} (h : E' = liftE Δ₀ Δ'₀ E) :
    LiftConj np' np (E', prefE [Step.tens_l] E') (E, prefE [Step.tens_l] E) := by
  refine ⟨fun Δ' Δ h1 h2 => ?_, fun b' b h1 h2 => ?_⟩
  · rw [hd'] at h1; rw [hd] at h2
    simp only [Option.some.injEq] at h1 h2
    subst h1 h2
    exact h
  · rw [hb'] at h1; rw [hb] at h2
    simp only [Option.some.injEq] at h1 h2
    subst h1 h2
    rw [h]
    exact (liftEB_prefE (b := .disc Δ₀ .nil) (b' := .disc Δ'₀ .nil) (δ := Δ₀) (δ' := Δ'₀) (pre := [Step.tens_l])
      (pre' := [Step.tens_l]) (fun q => by simp [liftPosB]) E).symm

theorem liftE_prefE_B {Δ Δ' : Disc Letter (Piece P)} {b b' : Body Letter (Piece P)} {pre pre' : List Step}
    (h : ∀ q, liftPos Δ Δ' (pre ++ q) = pre' ++ liftPosB b b' q) (E : List GeomEntry) :
    liftE Δ Δ' (prefE pre E) = prefE pre' (liftEB b b' E) := by
  simp [liftE, liftEB, prefE, h]

theorem liftConj_compParts (ws : WordProgram) {na' na nb' nb : NodeParts P} (hp : na'.port = na.port)
    {X' X : List GeomEntry} (hX : ∀ b' b, nb'.body = some b' → nb.body = some b → X' = liftEB b b' X) :
    LiftConj (compParts Cat ws na' nb') (compParts Cat ws na nb)
      (prefE [Step.compR] X', prefE [Step.tens_l] (prefE [Step.compR] X'))
      (prefE [Step.compR] X, prefE [Step.tens_l] (prefE [Step.compR] X)) := by
  unfold compParts
  rw [hp]
  rcases hl : na.port with _ | l
  · exact liftConj_none_left _ _ _
  rcases hB' : nb'.body with _ | bb' <;> rcases hB : nb.body with _ | bb <;> simp only []
  · exact liftConj_none_left _ _ _
  · exact liftConj_none_left _ _ _
  · exact liftConj_none_right _ _ _
  split_ifs
  · apply liftConj_discParts
    rw [hX bb' bb hB' hB]
    exact (liftE_prefE_B (fun q => by simp [liftPos]) _).symm
  · exact liftConj_none_left _ _ _

theorem gapsOK_iff (ws : WordProgram) {Δ' Δ : Disc Letter (Piece P)} (h : SeamRelW Δ' Δ) (T : List Item) :
    GapsOK Cat ws Δ' T ↔ GapsOK Cat ws Δ T := by
  unfold GapsOK
  simp only [SeamRelW.placeable_iff (plusKinds Cat ws) h]

theorem juxt_liftEB {ba' ba bb' bb : Body Letter (Piece P)} (hrelA : BodyRelW ba' ba) {A B : List GeomEntry}
    (hA : ∀ x ∈ A, ∃ k < ba.items.length, ∃ rr, x.1 = tensRs k ++ Step.tens_l :: rr) :
    liftEB (ba.append bb) (ba'.append bb') (A ++ prefE (tensRs ba.items.length) B) =
      liftEB ba ba' A ++ prefE (tensRs ba.items.length) (liftEB bb bb' B) := by
  unfold liftEB
  rw [List.map_append]
  congr 1
  · refine List.map_congr_left fun x hx => ?_
    obtain ⟨k, hk, rr, h⟩ := hA x hx
    rw [h, liftPosB_append_left bb' bb hrelA k rr hk]
  · simp [prefE, liftPosB_append_right bb' bb hrelA]

theorem liftE_rotate (ws : WordProgram) (c : List Item) (da da' : Disc Letter (Piece P)) (Y : Word) (L R : Word)
    (pp : Piece P) (o : ℕ) (A : List GeomEntry) :
    liftE (.pairing (wrapItems Cat ws da c) [] Y R pp) (.pairing (wrapItems Cat ws da' c) [] Y R pp)
        (prefE ([Step.compL] ++ p36WrapSteps c.length) A ++ rotateE Cat ws c o) =
      prefE ([Step.compL] ++ p36WrapSteps c.length) (liftE da da' A) ++ rotateE Cat ws c o := by
  obtain ⟨h1, h2⟩ := liftPos_wrapItems Cat ws c da da'
  rw [liftE_append]
  congr 1
  · refine liftE_prefE (fun q => ?_) A
    rw [List.append_assoc, List.singleton_append, liftPos_pairing, h1]
    rfl
  · simp only [liftE, rotateE, List.map_map, Function.comp_def]
    refine List.map_congr_left fun j hj => ?_
    simp only [List.singleton_append, liftPos_pairing, h2 j (List.mem_range.mp hj)]

variable (cands : Bool → List Letter)

/-- **The parts of every node with the seams have seams over wraps inserted into those without**, and the same local
tensor in their port. -/
def Record.SeamPartsRel : Prop :=
  ∀ j, Option.Rel SeamRelW (Record.partsAt' Cat leg cands K r j).disc (Record.partsAt Cat leg K r j).disc ∧
    Option.Rel BodyRelW (Record.partsAt' Cat leg cands K r j).body (Record.partsAt Cat leg K r j).body ∧
    (Record.partsAt' Cat leg cands K r j).port = (Record.partsAt Cat leg K r j).port

/-- The entries of the node `i` with the seams are those without, moved. -/
def Record.LiftAt (i o : ℕ) : Prop :=
  LiftConj (Record.partsAt' Cat leg cands K r i) (Record.partsAt Cat leg K r i)
    (Record.wrapEs' Cat K r leg cands i o) (Record.wrapEs Cat K r leg i o)

theorem orel_some_some {α β : Type} {R : α → β → Prop} {x' : Option α} {x : Option β} {a' : α} {a : β}
    (h : Option.Rel R x' x) (h' : x' = some a') (h₀ : x = some a) : R a' a := by
  subst h' h₀; cases h; assumption

/-- **The entries of the disc with seams of every node are those of its disc, moved past the seams.** -/
theorem Record.wrapEs'_lift (hR : Record.SeamPartsRel Cat K r leg cands) : ∀ i o, Record.LiftAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.LiftAt, partsAt_of_ge Cat K r leg (Nat.le_of_not_lt hi)]
    exact liftConj_none_right _ _ _
  have hsub : ∀ (a : ℕ) (p : List Step),
      LiftConj (Record.envParts' Cat leg cands K r i a) (Record.envParts Cat K r leg i a)
        (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], []))
        (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])) := by
    intro a p
    by_cases ha : a < i
    · simp only [Record.envParts', Record.envParts, ha, ↓reduceIte]
      exact ih a ha _
    · simp only [Record.envParts', Record.envParts, ha, ↓reduceIte]
      exact liftConj_none_left _ _ _
  have hrel : ∀ a, Option.Rel SeamRelW (Record.envParts' Cat leg cands K r i a).disc
      (Record.envParts Cat K r leg i a).disc ∧
      Option.Rel BodyRelW (Record.envParts' Cat leg cands K r i a).body (Record.envParts Cat K r leg i a).body ∧
      (Record.envParts' Cat leg cands K r i a).port = (Record.envParts Cat K r leg i a).port := by
    intro a
    by_cases ha : a < i
    · simp only [Record.envParts', Record.envParts, ha, ↓reduceIte]
      exact hR a
    · simp only [Record.envParts', Record.envParts, ha, ↓reduceIte]
      exact ⟨.none, .none, by first | rfl | trivial⟩
  have henv : (fun j => if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩) =
      Record.envParts Cat K r leg i := rfl
  rw [Record.LiftAt, partsAt'_eq_env Cat leg cands K r i hi, partsAt_eq Cat leg K r i hi, henv, Record.wrapEs',
    Record.wrapEs]
  simp only [hi, ↓reduceDIte, dite_eq_ite]
  generalize r.exprs[i] = E
  by_cases hrm : ∃ tR tL j k, E = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := hrm
    rw [nodePartsWith_rotMap]
    simp only [nodeParts]
    unfold rotMapDisc' rotMapDisc
    rcases hdJ' : (Record.envParts' Cat leg cands K r i j).disc with _ | dJ'
    · exact liftConj_none_left _ _ _
    rcases hdJ : (Record.envParts Cat K r leg i j).disc with _ | dJ
    · exact liftConj_none_right _ _ _
    rcases hR : r.exprLegs K tR with _ | lR
    · exact liftConj_none_left _ _ _
    rcases hL : r.exprLegs K tL with _ | lL
    · exact liftConj_none_left _ _ _
    rcases hJ : r.exprLegs K j with _ | lJ
    · exact liftConj_none_left _ _ _
    simp only []
    rcases hcJ : splitItems r.program k lJ.2 with _ | cJ
    · exact liftConj_none_left _ _ _
    rcases hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
    · exact liftConj_none_left _ _ _
    rcases hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
    · exact liftConj_none_left _ _ _
    rcases hcLt : splitItems r.program k lL.2 with _ | cLt
    · exact liftConj_none_left _ _ _
    rcases hcRt : splitItems r.program k lR.2 with _ | cRt
    · exact liftConj_none_left _ _ _
    simp only []
    by_cases hall : cJ.1.all (itemIsNode r.program) = true
    swap
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      exact liftConj_none_left _ _ _
    simp only [hall, ↓reduceIte]
    rcases hoR : rotSidePieces Cat r.program leg K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
    · exact liftConj_none_left _ _ _
    rcases hoL : rotSidePieces Cat r.program leg K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
    · exact liftConj_none_left _ _ _
    simp only []
    rcases hss : seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
        ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss
    · simp only [Option.map_none]
      exact liftConj_none_left _ _ _
    simp only [Option.map_some]
    apply liftConj_discParts
    rw [(hsub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 dJ' dJ hdJ' hdJ]
    exact (liftE_rotMapE Cat r.program oR oL ss cJ.1 cJ.2 dJ dJ' _ _).symm
  have hne : ∀ tR tL j k, E ≠ .rotMap tR tL j k := fun a b c d h => hrm ⟨a, b, c, d, h⟩
  rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
  cases E with
  | cup p =>
      simp only [nodeParts]
      refine ⟨fun Δ' Δ h1 h2 => ?_, fun b' b h1 h2 => ?_⟩
      · simp only [Option.some.injEq] at h1 h2; subst h1 h2; exact (liftE_refl _ _).symm
      · simp only [Option.some.injEq] at h1 h2; subst h1 h2; simp [liftEB, liftPosB_refl]
  | ident p => exact liftConj_nil _ _
  | fixed t sr tg => exact liftConj_nil _ _
  | fixedMap t sr tg => exact liftConj_nil _ _
  | transport p w inv => exact liftConj_nil _ _
  | juxt a b =>
      simp only [nodeParts]
      refine ⟨fun Δ' Δ h1 h2 => ?_, fun b' b0 h1 h2 => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1 h2
        obtain ⟨da', hda', db', hdb', rfl⟩ := h1
        obtain ⟨da, hda, db, hdb, rfl⟩ := h2
        rw [liftE_append, (hsub a [Step.tens_l]).1 da' da hda' hda, (hsub b [Step.tens_r]).1 db' db hdb' hdb]
        dsimp only
        congr 1
        · exact (liftE_prefE (δ := da) (δ' := da') (fun q => by simp [liftPos, liftPosB]) _).symm
        · exact (liftE_prefE (δ := db) (δ' := db') (fun q => by simp [liftPos, liftPosB]) _).symm
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1 h2
        obtain ⟨ba', hba', bb', hbb', rfl⟩ := h1
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := h2
        have hrelA : BodyRelW ba' ba := orel_some_some (hrel a).2.1 hba' hba
        obtain ⟨ha, hpa⟩ := envParts_body Cat K r leg hba
        rw [(hsub a [Step.tens_l]).2 ba' ba hba' hba, (hsub b [Step.tens_r]).2 bb' bb hbb' hbb]
        simp only [hba', hba, Option.map_some, Option.getD_some, BodyRelW.items_length hrelA]
        refine (juxt_liftEB hrelA ?_).symm
        simp only [ha, ↓reduceIte]
        exact Record.wrapEs_body_shape Cat K r leg a _ ba hpa
  | mtensor a b =>
      simp only [nodeParts]
      refine ⟨fun Δ' Δ h1 h2 => ?_, fun b' b0 h1 h2 => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1 h2
        obtain ⟨da', hda', db', hdb', rfl⟩ := h1
        obtain ⟨da, hda, db, hdb, rfl⟩ := h2
        rw [liftE_append, (hsub a [Step.tens_l]).1 da' da hda' hda, (hsub b [Step.tens_r]).1 db' db hdb' hdb]
        dsimp only
        congr 1
        · exact (liftE_prefE (δ := da) (δ' := da') (fun q => by simp [liftPos, liftPosB]) _).symm
        · exact (liftE_prefE (δ := db) (δ' := db') (fun q => by simp [liftPos, liftPosB]) _).symm
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1 h2
        obtain ⟨ba', hba', bb', hbb', rfl⟩ := h1
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := h2
        have hrelA : BodyRelW ba' ba := orel_some_some (hrel a).2.1 hba' hba
        obtain ⟨ha, hpa⟩ := envParts_body Cat K r leg hba
        rw [(hsub a [Step.tens_l]).2 ba' ba hba' hba, (hsub b [Step.tens_r]).2 bb' bb hbb' hbb]
        simp only [hba', hba, Option.map_some, Option.getD_some, BodyRelW.items_length hrelA]
        refine (juxt_liftEB hrelA ?_).symm
        simp only [ha, ↓reduceIte]
        exact Record.wrapEs_body_shape Cat K r leg a _ ba hpa
  | close a n p =>
      simp only [nodeParts]
      rcases hA' : (Record.envParts' Cat leg cands K r i a).disc with _ | da' <;>
        rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) with _ | cd <;>
        simp only [] <;>
        first
        | exact liftConj_none_left _ _ _
        | exact liftConj_none_right _ _ _
        | (apply liftConj_discParts
           rw [(hsub a [Step.compL]).1 da' da hA' hA]
           exact (liftE_prefE (fun q => liftPos_pairing _ _ _ _ _ _ _ _ _ _ q) _).symm)
  | scalar c a =>
      simp only [nodeParts]
      exact hsub a []
  | apply m a =>
      simp only [nodeParts]
      exact liftConj_compParts Cat r.program (hrel a).2.2 (hsub m [Step.compR]).2
  | mcomp a b =>
      simp only [nodeParts, regroupParts]
      have hcomp := liftConj_compParts Cat r.program (na' := Record.envParts' Cat leg cands K r i a)
        (na := Record.envParts Cat K r leg i a) (hrel a).2.2 (hsub b [Step.compR]).2
      rw [(hrel b).2.2]
      have hA := (hrel a).1
      rcases hA' : (Record.envParts' Cat leg cands K r i a).disc with _ | Δa' <;>
        rcases hA0 : (Record.envParts Cat K r leg i a).disc with _ | Δa
      · simpa using hcomp
      · rw [hA', hA0] at hA; cases hA
      · rw [hA', hA0] at hA; cases hA
      have hrelΔ : SeamRelW Δa' Δa := orel_some_some hA hA' hA0
      rcases hB : (Record.envParts Cat K r leg i b).port with _ | tb <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only []
      · simpa using hcomp
      · simpa using hcomp
      · simpa using hcomp
      rw [gapsOK_iff Cat r.program hrelΔ T]
      by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
      · simp only [hc, and_self, ↓reduceIte]
        exact liftConj_discParts ((hsub a [Step.compL]).1 Δa' Δa hA' hA0)
      · simp only [hc, ↓reduceIte]
        simpa using hcomp
  | bend a n =>
      simp only [nodeParts]
      rcases hA' : (Record.envParts' Cat leg cands K r i a).disc with _ | da' <;>
        rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.1) with _ | c <;>
        simp only [] <;>
        first
        | exact liftConj_none_left _ _ _
        | exact liftConj_none_right _ _ _
        | (apply liftConj_discParts
           rw [(hsub a [Step.compR, Step.tens_r]).1 da' da hA' hA]
           exact (liftE_prefE (δ := da) (δ' := da') (fun q => by simp [liftPos, liftPosB]) _).symm)
  | rotate a k =>
      simp only [nodeParts]
      rcases hA' : (Record.envParts' Cat leg cands K r i a).disc with _ | da' <;>
        rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c <;>
        simp only []
      all_goals try first
        | exact liftConj_none_left _ _ _
        | exact liftConj_none_right _ _ _
      apply liftConj_discParts
      rw [(hsub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 da' da hA' hA]
      exact (liftE_rotate Cat r.program c.1 da da' _ [] _ _ o _).symm
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c
      · simp only []
        exact liftConj_none_left _ _ _
      have hA := (hrel a).1
      rcases hA' : (Record.envParts' Cat leg cands K r i a).disc with _ | da' <;>
        rcases hA0 : (Record.envParts Cat K r leg i a).disc with _ | da <;> simp only [Option.map_none, Option.map_some]
      · exact liftConj_none_left _ _ _
      · exact liftConj_none_left _ _ _
      · exact liftConj_none_right _ _ _
      have hrelΔ : SeamRelW da' da := orel_some_some hA hA' hA0
      refine liftConj_discLike rfl rfl rfl rfl ?_
      rw [(hsub a [Step.compL]).1 da' da hA' hA0]
      exact liftE_insCupsE (plusKinds Cat r.program) hrelΔ _ _ _ _
  | detached t w => exact liftConj_self _ _
  | rotMap tR tL j k => exact absurd rfl (hne tR tL j k)

end SymPlGH.Paper.Section14Composite
