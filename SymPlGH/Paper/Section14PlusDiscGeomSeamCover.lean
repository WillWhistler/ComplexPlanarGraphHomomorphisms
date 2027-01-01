module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryCover
public import SymPlGH.Paper.Section14PlusDiscGeomSeamNodes

/-!
# Every wrap and every bend of the discs with seams has an entry (Lemma 14.36)

The entries of `Record.wrapEs'` cover the family of the disc of every node of the expressions in the family with seams,
and the family of its construction (C1) (`Record.wrapEs'_cover`): every wrap and every bend of the family has an entry
at its position with its string. The seams are local tensors in their ports (C1), neither wraps nor bends.

* `SeamLayer`: the wraps and bends of an outer disc are those of an inner one, under a prefix of steps;
* `family_rotWraps'`: the wraps of a chain of wraps with seams, at `seamWrapSteps`, and the disc inside, at
  `seamInnerSteps`;
* `famCovered_rotDisc'`: the disc of the map of a rotated form with the seams;
* `Record.wrapEs'_cover`, `Record.wrapEs'_pruned_cover`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Layers

variable {W A : Type}

/-- **The wraps and bends of the family of `Y` are those of the family of `X`**, under the prefix `pre`. -/
def SeamLayer (pre : List Step) (X Y : Disc W A) : Prop :=
  ∀ e ∈ Y.family, ∀ S, e.1.str = some S → ∃ e' ∈ X.family, e.2 = pre ++ e'.2 ∧ e'.1.str = some S

theorem seamLayer_refl (X : Disc W A) : SeamLayer [] X X :=
  fun e he _ hS => ⟨e, he, rfl, hS⟩

theorem seamLayer_trans {p₁ p₂ : List Step} {X Y Z : Disc W A} (h₁ : SeamLayer p₁ X Y) (h₂ : SeamLayer p₂ Y Z) :
    SeamLayer (p₂ ++ p₁) X Z := by
  intro e he S hS
  obtain ⟨e₁, he₁, h1, hS₁⟩ := h₂ e he S hS
  obtain ⟨e₂, he₂, h2, hS₂⟩ := h₁ e₁ he₁ S hS₁
  exact ⟨e₂, he₂, by rw [h1, h2, List.append_assoc], hS₂⟩

theorem seamLayer_local (p : List W) (l : Term W A) (X : Disc W A) :
    SeamLayer [Step.compR, Step.tens_l] X (.local p (some l) (.disc X .nil)) := by
  intro e he S hS
  simp only [Disc.family, Body.family, List.map_nil, List.append_nil, List.map_map, List.mem_cons, List.mem_map,
    Function.comp] at he
  rcases he with rfl | ⟨e₀, he₀, rfl⟩
  · simp [Disc.str] at hS
  · exact ⟨e₀, he₀, rfl, hS⟩

theorem seamLayer_pairing (X : Disc W A) (L Y R : List W) (pp : A) :
    SeamLayer [Step.compL] X (.pairing X L Y R pp) := by
  intro e he S hS
  simp only [Disc.family, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨e₀, he₀, rfl⟩
  · simp [Disc.str] at hS
  · exact ⟨e₀, he₀, rfl, hS⟩

end Layers

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem seamLayer_adjR (oR oL : Option (RotSide P)) (X : Disc Letter (Piece P)) :
    SeamLayer (inclPre oR) X (adjR Cat oR oL X) := by
  cases oR with
  | none => exact seamLayer_refl X
  | some sp => exact seamLayer_local _ _ X

theorem seamLayer_adjL (oR oL : Option (RotSide P)) (X : Disc Letter (Piece P)) :
    SeamLayer (inclPre oL) X (adjL Cat oR oL X) := by
  cases oL with
  | none => exact seamLayer_refl X
  | some sp => exact seamLayer_local _ _ X

theorem seamLayer_inclR (oR oL : Option (RotSide P)) (X : Disc Letter (Piece P)) :
    SeamLayer (inclPre oR) X (inclR oR oL X) := by
  cases oR with
  | none => exact seamLayer_refl X
  | some sp => exact seamLayer_local _ _ X

theorem seamLayer_inclL (oR oL : Option (RotSide P)) (X : Disc Letter (Piece P)) :
    SeamLayer (inclPre oL) X (inclL Cat oR oL X) := by
  cases oL with
  | none => exact seamLayer_refl X
  | some sp => exact seamLayer_local _ _ X

theorem seamLayer_seamAdjR (oL sR : Option (RotSide P)) (X : Disc Letter (Piece P)) :
    SeamLayer (inclPre sR) X (seamAdjR Cat oL sR X) := by
  cases sR with
  | none => exact seamLayer_refl X
  | some sp => exact seamLayer_local _ _ X

theorem seamLayer_seamInclR (oL sR : Option (RotSide P)) (X : Disc Letter (Piece P)) :
    SeamLayer (inclPre sR) X (seamInclR Cat oL sR X) := by
  cases sR with
  | none => exact seamLayer_refl X
  | some sp => exact seamLayer_local _ _ X

/-- **A seam** moves the wraps and bends inside it by `seamPre`. -/
theorem seamLayer_seamDisc (oR oL : Option (RotSide P)) (ps : Option (RotSide P) × Option (RotSide P))
    (X : Disc Letter (Piece P)) : SeamLayer (seamPre ps) X (seamDisc Cat oR oL ps X) := by
  have h := seamLayer_trans (seamLayer_trans (seamLayer_trans (seamLayer_seamInclR Cat oL ps.1 X)
    (seamLayer_seamAdjR Cat oL ps.1 _)) (seamLayer_inclL Cat oR ps.2 _)) (seamLayer_adjL Cat oR ps.2 _)
  simpa [seamPre, seamDisc, List.append_assoc] using h

/-- **The wraps of a chain of wraps with seams** (`rotWraps'`): a wrap or bend of its family is the wrap number `t`
with the string of the port `t`, at `seamWrapSteps`, or one of the disc inside, at `seamInnerSteps`. -/
theorem family_rotWraps' (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P))
      (e : Disc Letter (Piece P) × List Step), e ∈ (rotWraps' Cat ws oR oL ss D Δ).family → ∀ S, e.1.str = some S →
        (∃ t < D.length, e.2 = seamWrapSteps ss t ∧ S = Cat.pws ws [D.getD t (0, false)]) ∨
          ∃ e' ∈ Δ.family, e.2 = seamInnerSteps ss D.length ++ e'.2 ∧ e'.1.str = some S
  | ss, [], Δ, e, he, S, hS => Or.inr ⟨e, he, by simp [seamInnerSteps], hS⟩
  | ss, [q], Δ, e, he, S, hS => by
      simp only [rotWraps', rotWrap, Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · simp only [Disc.str, Option.some.injEq] at hS
        exact Or.inl ⟨0, by simp, rfl, by simp [hS]⟩
      · exact Or.inr ⟨e₀, he₀, by simp [seamInnerSteps], hS⟩
  | ss, q :: q' :: rest, Δ, e, he, S, hS => by
      simp only [rotWraps', rotWrap, Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · simp only [Disc.str, Option.some.injEq] at hS
        exact Or.inl ⟨0, by simp, rfl, by simp [hS]⟩
      obtain ⟨e₁, he₁, h1, hS₁⟩ := seamLayer_seamDisc Cat oR oL _ _ e₀ he₀ S hS
      rcases family_rotWraps' oR oL ss.tail (q' :: rest) Δ e₁ he₁ S hS₁ with ⟨t, ht, h2, h3⟩ | ⟨e', he', h2, h3⟩
      · refine Or.inl ⟨t + 1, by simp at ht ⊢; omega, ?_, by simpa using h3⟩
        simp only [seamWrapSteps, h1, h2, List.append_assoc]
      · refine Or.inr ⟨e', he', ?_, h3⟩
        simp only [List.length_cons, seamInnerSteps, h1, h2, List.append_assoc]

/-- **The disc of the map of a rotated form with the seams** is covered by `rotMapE'`. -/
theorem famCovered_rotDisc' {oR oL : Option (RotSide P)} (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) {dJ : Disc Letter (Piece P)} {es : List (List Step × Word × OccKey)}
    (h : FamCovered dJ.family es) (base : ℕ) :
    FamCovered (rotDisc' Cat ws oR oL ss c₁ c₂ dJ).family (rotMapE' Cat ws oR oL ss c₁ base es) := by
  have hout : SeamLayer ([Step.compL] ++ (inclPre oR ++ inclPre oL))
      (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))
      (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) := by
    unfold rotDisc'
    exact seamLayer_trans (seamLayer_trans (seamLayer_inclL Cat oR oL _) (seamLayer_inclR oR oL _))
      (seamLayer_pairing _ _ _ _ _)
  have hin := seamLayer_trans (seamLayer_adjR Cat oR oL dJ) (seamLayer_adjL Cat oR oL _)
  intro e he S hS
  obtain ⟨e₁, he₁, h1, hS₁⟩ := hout e he S hS
  rcases family_rotWraps' Cat ws oR oL ss _ _ e₁ he₁ S hS₁ with ⟨t, ht, h2, h3⟩ | ⟨e', he', h2, h3⟩
  · refine ⟨ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t), List.mem_append_left _
      (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, ?_⟩)⟩
    simp only [h1, h2, h3, List.append_assoc]
  · obtain ⟨e'', he'', h4, hS''⟩ := hin e' he' S h3
    obtain ⟨k, hk⟩ := h e'' he'' S hS''
    refine ⟨k, List.mem_append_right _ (List.mem_map.mpr ⟨_, hk, ?_⟩)⟩
    simp only [h1, h2, h4, List.append_assoc]

/-! ## The nodes of the expressions -/

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- **The entries of the node `i` cover its families in the family with seams.** -/
def Record.CovAt' (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → FamCovered Δ.family (Record.wrapEs' Cat K r leg cands i o).1) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b → FamCovered b.family (Record.wrapEs' Cat K r leg cands i o).2)

theorem Record.wrapEs'_cover : ∀ i o, Record.CovAt' Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.CovAt', partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hsub : ∀ (a : ℕ) (p : List Step),
      (∀ Δ, (Record.envParts' Cat leg cands K r i a).disc = some Δ →
        FamCovered Δ.family (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).1) ∧
      (∀ b, (Record.envParts' Cat leg cands K r i a).body = some b →
        FamCovered b.family (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).2) := by
    intro a p
    by_cases ha : a < i
    · simp only [Record.envParts', ha, ↓reduceIte]
      exact ih a ha _
    · simp only [Record.envParts', ha, ↓reduceIte]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  rw [Record.CovAt', partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs']
  simp only [hi, ↓reduceDIte, dite_eq_ite]
  generalize r.exprs[i] = E
  by_cases hrm : ∃ tR tL j k, E = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := hrm
    rw [nodePartsWith_rotMap]
    split
    · rename_i Δ hΔ
      unfold rotMapDisc' at hΔ
      rcases hdJ : (Record.envParts' Cat leg cands K r i j).disc with _ | dJ
      · simp [hdJ] at hΔ
      rcases hR : r.exprLegs K tR with _ | lR
      · simp [hdJ, hR] at hΔ
      rcases hL : r.exprLegs K tL with _ | lL
      · simp [hdJ, hR, hL] at hΔ
      rcases hJ : r.exprLegs K j with _ | lJ
      · simp [hdJ, hR, hL, hJ] at hΔ
      simp only [hdJ, hR, hL, hJ] at hΔ ⊢
      rcases hcJ : splitItems r.program k lJ.2 with _ | cJ
      · simp [hcJ] at hΔ
      rcases hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
      · simp [hcJ, hcR] at hΔ
      rcases hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
      · simp [hcJ, hcR, hcL] at hΔ
      rcases hcLt : splitItems r.program k lL.2 with _ | cLt
      · simp [hcJ, hcR, hcL, hcLt] at hΔ
      rcases hcRt : splitItems r.program k lR.2 with _ | cRt
      · simp [hcJ, hcR, hcL, hcLt, hcRt] at hΔ
      simp only [hcJ, hcR, hcL, hcLt, hcRt] at hΔ ⊢
      split_ifs at hΔ with hall
      · rcases hoR : rotSidePieces Cat r.program leg K i 0 3
            (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
            (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
        · simp [hoR] at hΔ
        rcases hoL : rotSidePieces Cat r.program leg K i 1 2
            (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
            (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
        · simp [hoR, hoL] at hΔ
        rcases hss : seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
            ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss
        · simp [hoR, hoL, hss] at hΔ
        simp only [hoR, hoL, hss, Option.map_some, Option.some.injEq] at hΔ ⊢
        subst hΔ
        exact cov_discParts (famCovered_rotDisc' Cat r.program ss cJ.1 cJ.2
          ((hsub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 dJ hdJ) _)
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

  have hne : ∀ tR tL j k, E ≠ .rotMap tR tL j k := fun a b c d h => hrm ⟨a, b, c, d, h⟩
  rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
  cases E with
  | cup p =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ
        intro e he S hS
        simp only [Disc.family, List.mem_singleton] at he; subst he
        simp only [Disc.str, Option.some.injEq] at hS; subst hS
        exact ⟨_, List.mem_singleton_self _⟩
      · simp only [Option.some.injEq] at hb; subst hb
        intro e he S hS
        simp only [Body.family, Disc.family, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at he
        subst he
        simp only [Disc.str, Option.some.injEq] at hS; subst hS
        exact ⟨ownKey (Cat.flatAddr r.program p, false) o, by simp [prefE]⟩
  | ident p =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => by simp at hΔ, fun b hb => ?_⟩
      simp only [Option.some.injEq] at hb; subst hb
      exact famCovered_nil _
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da cd hda hcd
        exact cov_discParts (by
          intro e he S hS
          simp only [Disc.family, List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨e₀, he₀, rfl⟩
          · simp [Disc.str] at hS
          obtain ⟨k, hk⟩ := (hsub a [Step.compL]).1 da hda e₀ he₀ S hS
          exact ⟨k, List.mem_map.mpr ⟨_, hk, rfl⟩⟩)
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | scalar c a =>
      simp only [nodeParts]
      simpa using hsub a []
  | fixed t sr tg =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
        · simp only [localParts, Option.some.injEq] at hb; subst hb
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | fixedMap t sr tg =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
        · simp only [localParts, Option.some.injEq] at hb; subst hb
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | juxt a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        have hf : (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).family =
            (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)), []) ::
              ((da.family.map fun e => (e.1, [Step.tens_l] ++ e.2)) ++
                db.family.map fun e => (e.1, [Step.tens_r, Step.tens_l] ++ e.2)) := by
          simp [Disc.family, Body.family, Function.comp_def]
        rw [hf]
        exact famCovered_cons_none rfl (famCovered_append
          (famCovered_prefE ((hsub a [Step.tens_l]).1 da hda) _) (famCovered_prefE ((hsub b [Step.tens_r]).1 db hdb) _))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have := famCovered_bodyAppend ((hsub a [Step.tens_l]).2 ba hba) ((hsub b [Step.tens_r]).2 bb hbb)
        simpa [prefE, hba] using this
  | mtensor a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        have hf : (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).family =
            (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)), []) ::
              ((da.family.map fun e => (e.1, [Step.tens_l] ++ e.2)) ++
                db.family.map fun e => (e.1, [Step.tens_r, Step.tens_l] ++ e.2)) := by
          simp [Disc.family, Body.family, Function.comp_def]
        rw [hf]
        exact famCovered_cons_none rfl (famCovered_append
          (famCovered_prefE ((hsub a [Step.tens_l]).1 da hda) _) (famCovered_prefE ((hsub b [Step.tens_r]).1 db hdb) _))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have := famCovered_bodyAppend ((hsub a [Step.tens_l]).2 ba hba) ((hsub b [Step.tens_r]).2 bb hbb)
        simpa [prefE, hba] using this
  | apply m a =>
      simp only [nodeParts]
      have := cov_compParts Cat r (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i m)
        (hsub m [Step.compR]).2
      simpa using this
  | mcomp a b =>
      simp only [nodeParts, regroupParts]
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δa <;>
        rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | tb <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only [] <;>
        first
        | (by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
           · simp only [hc, and_self, ↓reduceIte]
             exact cov_discParts (by simpa using (hsub a [Step.compL]).1 Δa hA)
           · simp only [hc, ↓reduceIte]
             simpa using cov_compParts Cat r _ _ (hsub b [Step.compR]).2)
        | simpa using cov_compParts Cat r _ _ (hsub b [Step.compR]).2
  | bend a n =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        apply cov_discParts
        intro e he S hS
        simp only [Disc.family, Body.family, List.map_nil, List.append_nil, List.map_map,
          List.mem_cons, List.mem_map, Function.comp] at he
        rcases he with rfl | ⟨e₀, he₀, rfl⟩
        · simp [Disc.str] at hS
        obtain ⟨k, hk⟩ := (hsub a [Step.compR, Step.tens_r]).1 da hda e₀ he₀ S hS
        exact ⟨k, List.mem_map.mpr ⟨_, hk, rfl⟩⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotate a k =>
      simp only [nodeParts]
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c <;> simp only []
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      apply cov_discParts
      intro e he S hS
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · simp [Disc.str] at hS
      rcases family_wrapItems Cat r.program c.1 da e₀ he₀ S hS with ⟨j, hj, h1, h2⟩ | ⟨e', he', h1, h2⟩
      · exact ⟨ownKey ((dualPorts (Cat.ports r.program c.1)).getD j (0, false)) (o + 2 * j),
          List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by
            simp only [h1, h2, List.singleton_append]⟩)⟩
      · obtain ⟨k', hk'⟩ := (hsub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 da hA e' he' S h2
        exact ⟨k', List.mem_append_left _ (List.mem_map.mpr ⟨_, hk', by simp [h1]⟩)⟩
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
        rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;> simp only [hA, Option.map_none,
          Option.map_some]
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      have hI := famCovered_insertCups (K := plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) (wrapBlockKey Cat r
          (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) p false
          (wrapCuts (Cat.flatW (r.program.word p)).length 0
            (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·))))
        _ ((hsub a [Step.compL]).1 da hA)
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ; simpa using hI
      · simp only [Option.some.injEq] at hb; subst hb
        simpa [Body.family, prefE] using famCovered_prefE hI [Step.tens_l]
  | detached t w =>
      simp only [nodeParts]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          apply cov_discParts
          unfold detachedDisc at hΔ
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
          obtain ⟨incl, _, one, _, dt, hdt, two, _, rfl⟩ := hΔ
          have hT := detTree_cover Cat K r leg i (Cat.side m) t 2 _ dt hdt 2
            (o + (Cat.wl m).length + 10)
          have hf : (Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
              (.disc dt.1 .nil)).family =
              (Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
                (.disc dt.1 .nil), []) :: dt.1.family.map fun e => (e.1, [Step.compR, Step.tens_l] ++ e.2) := by
            simp [Disc.family, Body.family, Function.comp_def]
          rw [hf]
          exact famCovered_cons_none rfl (famCovered_prefE hT _)
        · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | transport p w inv =>
      simp only [nodeParts]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotMap tR tL j k => exact absurd rfl (hne tR tL j k)

/-- **Every wrap and every bend of the pruned family of the disc with seams of a node has an entry**, at its position
with its string. -/
theorem Record.wrapEs'_pruned_cover {i o : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt' Cat leg cands K r i = some Δ)
    (leaf : Disc Letter (Piece P) → Bool) {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ)
    {S : Word} (hS : e.1.str = some S) : ∃ k, (e.2, S, k) ∈ (Record.wrapEs' Cat K r leg cands i o).1 :=
  (Record.wrapEs'_cover Cat K r leg cands i o).1 Δ hΔ e (mem_family_of_mem_discPruned leaf Δ e he) S hS

end SymPlGH.Paper.Section14Composite
