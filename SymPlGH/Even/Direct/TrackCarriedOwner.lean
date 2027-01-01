module

public import SymPlGH.Even.Direct.TrackCarriedW
public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.NodeDecoMembers

/-!
# The positions carried by the recipe of an owner, without their members

Lemmas 14.24, 14.34 and 14.36. The reader layers of the recipe of an owner
carry, at an occurrence, the letters of its source segments and of its target segments but the leg of a decoder; at a
table of list `1`, the letters of its read source segments and then of its fresh target segments; at a cap, the letter
of every cut twice, the second time turned. On segments of one letter, with one member per segment at every creator
(`MemLens`, which holds for the creators read off the decorations, `memLens_of_creators`), these positions do not
depend on the members (`passCarriedS`, `passCarried_snd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Fresh

/-- **The positions carried by the readers of flagged segments**: the letter of every flagged segment, under
consecutive variables from `base`. -/
def freshS (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (fresh : ℕ → Bool) : List ((ℕ × ℕ × Bool) × ℕ) :=
  ((segsT.zipIdx).filter fun p => fresh p.2).mapIdx fun i p => ((p.1.1, 0, p.1.2.1), base + i)

/-- Projecting an indexed zip gives the indexed first list. -/
theorem map_zip_zipIdx {α β : Type} : ∀ (l : List α) (m : List β) (k : ℕ), l.length ≤ m.length →
    ((l.zip m).zipIdx k).map (fun p => (p.1.1, p.2)) = l.zipIdx k
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: m, k, h => by
      simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
      rw [map_zip_zipIdx l m (k + 1) (by simpa using h)]

/-- **The readers of flagged segments carry their letters**, whatever their members, one member per segment. -/
theorem freshCarried_snd (P : DecoProgram) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) (h : segsT.length ≤ msT.length) :
    (freshCarried P base segsT msT fresh).map Prod.snd = freshS base segsT fresh := by
  unfold freshCarried freshS
  rw [← map_zip_zipIdx segsT msT 0 h, List.filter_map]
  simp only [Function.comp_def]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]

end Fresh

section Pass

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The positions carried by the reader layers of a recipe**, without their members (as `passCarried`): at an
occurrence the letters of its source segments and of its target segments but the leg of a decoder; at a table of list
`1` the letters of its read source segments, then of its fresh target segments; at a cap the letter of every cut twice,
the second time turned; the variables counted from `offV`. -/
def passCarriedS : Recipe → ℕ → List ((ℕ × ℕ × Bool) × ℕ)
  | .coupon l s t, offV =>
      if NT.listOne l then
        (match inReadOf NT ws l (ra s) (ra t) with
          | some _ => freshS offV (segs (ra s)) (segInFresh NT segs l (ra s) (ra t))
          | none => []) ++
        freshS (offV + inVars NT ws l (ra s) (ra t)) (segs (ra t)) (segFresh NT segs l (ra s) (ra t))
      else match NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | some k => (unitRefs (segs (ra s))).mapIdx (fun j x => (x, offV + j)) ++
            match decoderLeg NT ws l (ra t) k with
            | some _ => (unitRefs (segs (ra t)).dropLast).mapIdx fun j x =>
                (x, offV + (R.signature.input k).length + 1 + j)
            | none => (unitRefs (segs (ra t))).mapIdx fun j x => (x, offV + (R.signature.input k).length + 1 + j)
        | none => []
  | .identity _, _ => []
  | .cup _, _ => []
  | .cap w, offV => (cutsAt w).zipIdx.flatMap fun ci =>
      [((((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2),
        ((((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0,
          !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1), offV + ci.2)]
  | .comp f g, offV => passCarriedS f offV ++ passCarriedS g (offV + nVars (recipeC NT ws ra cutsAt f))
  | .tensor f g, offV => passCarriedS f offV ++ passCarriedS g (offV + nVars (recipeC NT ws ra cutsAt f))

variable (cw cv : ℕ → List AccTerm) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool)

/-- **One member per segment at every creator of a recipe** (the lengths in `AtomsOK`): the readers of the fresh
outputs of a table of list `1`, the outputs of an occurrence and a cup. -/
def MemLens : Recipe → ℕ → ℕ → Prop
  | .coupon l s t, offW, offV =>
      if NT.listOne l then (cw (offW + inWords NT ws l (ra s) (ra t))).length = (segs (ra t)).length
      else (cv offV).length = (segs (ra t)).length
  | .identity _, _, _ => True
  | .cup w, offW, _ => (cw offW).length = (segs (ra w)).length
  | .cap _, _, _ => True
  | .comp f g, offW, offV => MemLens f offW offV ∧
      MemLens g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
  | .tensor f g, offW, offV => MemLens f offW offV ∧
      MemLens g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))

/-- **The members of the target segments of a recipe are one per segment**, with one member per source segment and one
member per segment at every creator. -/
theorem length_memOut_lens : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r → MemLens NT ws ra cutsAt segs cw cv r offW offV →
    ms.length = (r.segSrc segs ra).length →
    (memOut NT ws ra cutsAt segs cw cv r offW offV ms).length = (r.segTgt segs ra).length
  | .coupon l s t, offW, offV, ms, hW, hM, _ => by
      cases hL : NT.listOne l
      · obtain ⟨-, -, h, -⟩ := hW
        obtain ⟨k, hk, -⟩ := h hL
        simp only [MemLens, hL, Bool.false_eq_true, ite_false] at hM
        simp only [memOut, hL, hk, Bool.false_eq_true, ite_false, Expr.segTgt]
        exact hM
      · simp only [MemLens, hL, ite_true] at hM
        simp only [memOut, hL, ite_true, Expr.segTgt]
        exact hM
  | .identity _, _, _, _, _, _, hl => hl
  | .cup w, offW, _, _, _, hM, _ => by
      simp only [MemLens] at hM
      simp [memOut, Expr.segTgt, dualSegs, hM]
  | .cap _, _, _, _, _, _, _ => by simp [memOut, Expr.segTgt]
  | .comp f g, offW, offV, ms, hW, hM, hl => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      simp only [memOut, Expr.segTgt]
      exact length_memOut_lens g _ _ _ hWg hM.2
        (by rw [length_memOut_lens f offW offV ms hWf hM.1 hl, length_eq_of_key ht])
  | .tensor f g, offW, offV, ms, hW, hM, hl => by
      simp only [Expr.segSrc, List.length_append] at hl
      simp only [memOut, Expr.segTgt, List.length_append]
      rw [length_memOut_lens f _ _ _ hW.1 hM.1 (by simp [armIn]; omega),
        length_memOut_lens g _ _ _ hW.2 hM.2 (by simp; omega)]

/-- **The positions carried by the reader layers of a recipe do not depend on their members**: on segments of one
letter, with one member per source segment and one member per segment at every creator. -/
theorem passCarried_snd : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
      MemLens NT ws ra cutsAt segs cw cv r offW offV →
      ms.length = (r.segSrc segs ra).length → (∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), P.len s.1 = 1) →
      (passCarried NT ws ra cutsAt segs cw cv P r offW offV ms).map Prod.snd = passCarriedS NT ws ra cutsAt segs r offV
  | .coupon l s t, offW, offV, ms, hW, hA, hl, hu => by
      have huS : ∀ x ∈ segs (ra s), P.len x.1 = 1 := hu s (by simp [Expr.addresses])
      have huT : ∀ x ∈ segs (ra t), P.len x.1 = 1 := hu t (by simp [Expr.addresses])
      have hl' : (segs (ra s)).length = ms.length := by simpa [Expr.segSrc] using hl.symm
      cases hL : NT.listOne l
      · obtain ⟨-, -, h, -⟩ := hW
        obtain ⟨k, hk, hin, -, -, -⟩ := h hL
        simp only [MemLens, hL, Bool.false_eq_true, ite_false] at hA
        simp only [passCarried, passCarriedS, hL, Bool.false_eq_true, ↓reduceIte, hk, List.map_append]
        rw [carriedAt_snd_unit P offV huS hl'.le]
        congr 1
        cases decoderLeg NT ws l (ra t) k with
        | some _ =>
            rw [carriedAt_snd_unit P _ (fun x hx => huT x (List.mem_of_mem_dropLast hx))
              (by rw [List.length_dropLast, hA]; omega)]
        | none => rw [carriedAt_snd_unit P _ huT (by rw [hA])]
      · simp only [MemLens, hL, ite_true] at hA
        simp only [passCarried, passCarriedS, hL, ↓reduceIte, List.map_append, inCarried]
        congr 1
        · cases inReadOf NT ws l (ra s) (ra t) with
          | none => rfl
          | some _ => exact freshCarried_snd P offV (segs (ra s)) ms _ hl'.le
        · exact freshCarried_snd P _ (segs (ra t)) _ _ (by rw [hA])
  | .identity _, _, _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _, _, _ => rfl
  | .cap w, _, offV, ms, _, _, _, _ => by
      simp only [passCarried, passCarriedS, List.map_flatMap, List.map_cons, List.map_nil]
  | .comp f g, offW, offV, ms, hW, hA, hl, hu => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut_lens NT ws ra cutsAt segs cw cv P X carries f offW offV ms hWf hA.1 hl,
          length_eq_of_key ht]
      simp only [passCarried, passCarriedS, List.map_append]
      rw [passCarried_snd f offW offV ms hWf hA.1 hl fun a ha => hu a (by simp [Expr.addresses, ha]),
        passCarried_snd g _ _ _ hWg hA.2 hlg fun a ha => hu a (by simp [Expr.addresses, ha])]
  | .tensor f g, offW, offV, ms, hW, hA, hl, hu => by
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]
        omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp
        omega
      simp only [passCarried, passCarriedS, List.map_append]
      rw [passCarried_snd f offW offV _ hW.1 hA.1 hlf fun a ha => hu a (by simp [Expr.addresses, ha]),
        passCarried_snd g _ _ _ hW.2 hA.2 hlg fun a ha => hu a (by simp [Expr.addresses, ha])]

variable (mem : ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The creators read off the decorations have one member per segment.** -/
theorem memLens_of_creators : ∀ (r : Recipe) (offW offV : ℕ), WordsOK NT ws ra cutsAt segs P X carries r →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV → MemLens NT ws ra cutsAt segs cw cv r offW offV
  | .coupon l s t, offW, offV, hW, hC => by
      obtain ⟨hcw, hcv⟩ := hC
      cases hL : NT.listOne l
      · obtain ⟨k, hk, -⟩ := hW.2.2.1 hL
        have hn : 0 < nVars (recipeC NT ws ra cutsAt (.coupon l s t)) := by
          cases hd : decoderLeg NT ws l (ra t) k with
          | none =>
              have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
                simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
              rw [hc]
              simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                List.length_nil]
              omega
          | some r =>
              have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
                simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
              rw [hc]
              simp only [decoderExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                List.length_nil]
              omega
        have e := hcv offV le_rfl (by omega)
        simp only [cvAt, hL, and_self, ite_true] at e
        simp [MemLens, hL, e]
      · have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
            inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
          wordCount_couponExpr_listOne hL
        have e := hcw (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
        simp only [cwAt, hL, and_self, ite_true] at e
        simp [MemLens, hL, e]
  | .identity _, _, _, _, _ => trivial
  | .cup w, offW, _, _, hC => by
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      simp [MemLens, e]
  | .cap _, _, _, _, _ => trivial
  | .comp f g, offW, offV, hW, hC => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      exact ⟨memLens_of_creators f offW offV hW.1 hCf, memLens_of_creators g _ _ hW.2.1 hCg⟩
  | .tensor f g, offW, offV, hW, hC => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      exact ⟨memLens_of_creators f offW offV hW.1 hCf, memLens_of_creators g _ _ hW.2 hCg⟩

end Pass

end CutGraph

end SymPlGH.Record.Direct
