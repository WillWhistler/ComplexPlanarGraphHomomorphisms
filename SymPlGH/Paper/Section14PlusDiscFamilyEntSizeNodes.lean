module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeParts
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeCup
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeTree
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeRot

/-! # One entry per wrap or bend in the family with seams -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P)
variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

def Record.SizeAt' (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → FamSized Δ.family (Record.wrapEs' Cat K r leg cands i o).1) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b → FamSized b.family (Record.wrapEs' Cat K r leg cands i o).2)

set_option maxHeartbeats 2800000 in
theorem Record.wrapEs'_size : ∀ i o, Record.SizeAt' Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.SizeAt', partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hsub : ∀ (a : ℕ) (p : List Step),
      (∀ Δ, (Record.envParts' Cat leg cands K r i a).disc = some Δ →
        FamSized Δ.family (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).1) ∧
      (∀ b, (Record.envParts' Cat leg cands K r i a).body = some b →
        FamSized b.family (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).2) := by
    intro a p
    by_cases ha : a < i
    · simp only [Record.envParts', ha, ↓reduceIte]
      exact ih a ha _
    · simp only [Record.envParts', ha, ↓reduceIte]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  rw [Record.SizeAt', partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs']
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
        exact sized_discParts (famSized_rotDisc' Cat r.program ss cJ.1 cJ.2
          ((hsub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 dJ hdJ) _)
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

  have hne : ∀ tR tL j k, E ≠ .rotMap tR tL j k := fun a b c d h => hrm ⟨a, b, c, d, h⟩
  rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
  cases E with
  | cup p =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ
        rfl
      · simp only [Option.some.injEq] at hb; subst hb
        rfl
  | ident p =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => by simp at hΔ, fun b hb => ?_⟩
      simp only [Option.some.injEq] at hb; subst hb
      rfl
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da cd hda hcd
        exact sized_discParts (by
          exact famSized_cons_none rfl (famSized_prefE ((hsub a [Step.compL]).1 da hda) [Step.compL]))
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | scalar c a =>
      simp only [nodeParts]
      simpa using hsub a []
  | fixed t sr tg =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          rfl
        · simp only [localParts, Option.some.injEq] at hb; subst hb
          rfl
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | fixedMap t sr tg =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          rfl
        · simp only [localParts, Option.some.injEq] at hb; subst hb
          rfl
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
        exact famSized_cons_none rfl (famSized_append
          (famSized_prefE ((hsub a [Step.tens_l]).1 da hda) _) (famSized_prefE ((hsub b [Step.tens_r]).1 db hdb) _))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have := famSized_bodyAppend ((hsub a [Step.tens_l]).2 ba hba) ((hsub b [Step.tens_r]).2 bb hbb)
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
        exact famSized_cons_none rfl (famSized_append
          (famSized_prefE ((hsub a [Step.tens_l]).1 da hda) _) (famSized_prefE ((hsub b [Step.tens_r]).1 db hdb) _))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have := famSized_bodyAppend ((hsub a [Step.tens_l]).2 ba hba) ((hsub b [Step.tens_r]).2 bb hbb)
        simpa [prefE, hba] using this
  | apply m a =>
      simp only [nodeParts]
      have := sized_compParts Cat r (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i m)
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
             exact sized_discParts (by simpa using (hsub a [Step.compL]).1 Δa hA)
           · simp only [hc, ↓reduceIte]
             simpa using sized_compParts Cat r _ _ (hsub b [Step.compR]).2)
        | simpa using sized_compParts Cat r _ _ (hsub b [Step.compR]).2
  | bend a n =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        apply sized_discParts
        simpa [FamSized, strCount, prefE, Disc.family, Body.family, Disc.str, List.countP_map,
          Function.comp_def] using ((hsub a [Step.compR, Step.tens_r]).1 da hda)
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotate a k =>
      simp only [nodeParts]
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c <;> simp only []
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      apply sized_discParts
      have ht := (hsub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 da hA
      unfold FamSized at ht ⊢
      simp only [Disc.family, strCount, Disc.str, List.countP_cons, List.countP_map, Function.comp_def]
      change strCount (wrapItems Cat r.program da c.1).family = _
      rw [strCount_wrapItems, ht]
      simp [prefE, rotateE]
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
        rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;> simp only [Option.map_none,
          Option.map_some]
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      have hI := famSized_insertCups (K := plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) (wrapBlockKey Cat r
          (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) p false
          (wrapCuts (Cat.flatW (r.program.word p)).length 0
            (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·))))
        _ ((hsub a [Step.compL]).1 da hA)
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ; simpa using hI
      · simp only [Option.some.injEq] at hb; subst hb
        simpa [Body.family, prefE] using famSized_prefE hI [Step.tens_l]
  | detached t w =>
      simp only [nodeParts]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          apply sized_discParts
          unfold detachedDisc at hΔ
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
          obtain ⟨incl, _, one, _, dt, hdt, two, _, rfl⟩ := hΔ
          have hT := detTree_size Cat K r leg i (Cat.side m) t 2 _ dt hdt 2
            (o + (Cat.wl m).length + 10)
          have hf : (Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
              (.disc dt.1 .nil)).family =
              (Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
                (.disc dt.1 .nil), []) :: dt.1.family.map fun e => (e.1, [Step.compR, Step.tens_l] ++ e.2) := by
            simp [Disc.family, Body.family, Function.comp_def]
          rw [hf]
          exact famSized_cons_none rfl (famSized_prefE hT _)
        · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | transport p w inv =>
      simp only [nodeParts]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotMap tR tL j k => exact absurd rfl (hne tR tL j k)


end SymPlGH.Paper.Section14Composite
