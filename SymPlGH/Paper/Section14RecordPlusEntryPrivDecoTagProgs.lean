module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoFold
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap

/-!
# The tags of the tokens as programs (Section 14.10; Lemma 14.37)

The tagged template of a node (`tagTm`) is computed from its template by a program (`tagTmP`), every literal token
replaced by its tag. So the tags of the tokens of the evaluation expression and of `D⁺` are programs
(`privTagsP`, `pubTagsP`), the folds of the tagged templates of the nodes (`templatesFold_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-! ## A tagged template -/

/-- The tagged segment `s` of the node `k`. -/
def tagSeg (k s : ℕ) : Seg → Seg
  | .inl L => .inl (L.mapIdx fun j _ => tagTok k s j)
  | .inr a => .inr a

theorem tagSegsFrom_eq (k : ℕ) : ∀ (s : ℕ) (segs : List Seg),
    tagSegsFrom k s segs = segs.mapIdx fun i g => tagSeg k (s + i) g
  | _, [] => rfl
  | s, g :: gs => by
      simp only [tagSegsFrom, List.mapIdx_cons]
      rw [tagSegsFrom_eq k (s + 1) gs]
      refine List.cons_eq_cons.mpr ⟨by cases g <;> rfl, ?_⟩
      congr 1
      funext i g'
      congr 1
      omega

section Prog

variable {Y : Type} {eY : BitEncoding Y} (kP : Program Y ℕ eY NB)

/-- The fields of a segment, as a program. -/
abbrev segFieldsP : Program Seg (Bool × List CToken × ℕ) segBits segFieldsBits :=
  injOutP segFieldsBits Seg.fields Seg.fields_injective

/-- **The tagged segment**, as a program on the enumerated segment and the context of the node. -/
def segTagProgram : Program ((ℕ × Seg) × Y) Seg (prodBitEncoding (prodBitEncoding NB segBits) eY) segBits :=
  let f := segFieldsP.comp ((projectSecond NB segBits).comp (projectFirst _ eY))
  let s := (projectFirst NB segBits).comp (projectFirst _ eY)
  let ctx := projectSecond (prodBitEncoding NB ctokenBits) (prodBitEncoding (prodBitEncoding NB segBits) eY)
  ifProgram ((projectFirst BB _).comp f)
    (segInrP ((projectSecond TB NB).comp ((projectSecond BB _).comp f)))
    (segInlP (mapWithProgram (enumProgram ((projectFirst TB NB).comp ((projectSecond BB _).comp f)))
      ((kP.comp ((projectSecond _ eY).comp ctx)).fanout ((s.comp ctx).fanout
        ((((projectFirst NB ctokenBits).comp (projectFirst _ _)).fanout (constant _ BB false)).fanout
          (constant _ PB (0, false)))))))

@[simp] theorem segTagProgram_run (i : ℕ) (g : Seg) (y : Y) : (segTagProgram kP).run ((i, g), y) = tagSeg (kP.run y) i g := by
  cases g with
  | inl L =>
      have hf : (segFieldsP.comp ((projectSecond NB segBits).comp (projectFirst (prodBitEncoding NB segBits) eY))).run
          ((i, Sum.inl L), y) = (false, L, 0) := rfl
      simp only [segTagProgram, ifProgram_run, hf, Bool.false_eq_true, ↓reduceIte, segInlP_run, tagSeg, Program.comp_run,
        projectFirst_run, projectSecond_run, mapWithProgram_run, enumProgram_run, Program.fanout_run, constant_run]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp
  | inr a =>
      have hf : (segFieldsP.comp ((projectSecond NB segBits).comp (projectFirst (prodBitEncoding NB segBits) eY))).run
          ((i, Sum.inr a), y) = (true, [], a) := rfl
      simp only [segTagProgram, ifProgram_run, hf, ↓reduceIte, segInrP_run, tagSeg, Program.comp_run, projectSecond_run,
        projectFirst_run]

end Prog

section Tm

variable {Z : Type} {eZ : BitEncoding Z} (kP : Program Z ℕ eZ NB) (tmP : Program Z (Option (List Seg)) eZ TmB)

/-- **The tagged template of a node**, as a program on the number of the node and its template. -/
def tagTmP : Program Z (Option (List Seg)) eZ TmB :=
  obindProgram tmP [] ((optionSome (listBitEncoding segBits)).comp
    (mapWithProgram (enumProgram (entProgram (listBitEncoding segBits))) (segTagProgram (kP.comp (projectSecond _ eZ)))))

@[simp] theorem tagTmP_run (z : Z) : (tagTmP kP tmP).run z = tagTm (kP.run z) (tmP.run z) := by
  unfold tagTmP tagTm
  rw [obindProgram_run]
  cases tmP.run z with
  | none => rfl
  | some segs =>
      simp only [Option.map_some, Program.comp_run, optionSome_run, mapWithProgram_run, enumProgram_run, entProgram_run]
      rw [tagSegsFrom_eq, Option.bind_some]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp [segTagProgram_run, Program.comp_run, projectSecond_run]

end Tm

/-! ## The tags of the two expressions -/

section Record

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)

/-- **The tags of the tokens of the evaluation expression**, as a program. -/
def privTagsP : Program Record (List CToken) recordData TB :=
  (optionGetD TB []).comp (getDP rRoot ((assembleFoldP 8 2).comp
    (rTmpls KP (tagTmP xI (evalTemplateP CP EP KP dZP dLP clP legR (K.arity + 1))))) none)

/-- **The tags of the tokens of `D⁺`**, as a program. -/
def pubTagsP : Program Record (List CToken) recordData TB :=
  (optionGetD TB []).comp (getDP rRoot ((assembleFoldP 8 2).comp
    (rTmpls KP (tagTmP xI (templateP CP KP legR (K.arity + 1))))) none)

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem fixedFits_of_runInv (r : Record) (hinv : RunInv K r) (i : ℕ) (hi : i < r.exprs.length) :
    FixedFits r.program (K.arity + 1) r.exprs[i] := by
  have := hinv.fixedArity _ (List.getElem_mem hi)
  generalize r.exprs[i] = e at this ⊢
  cases e <;> simp only [FixedFits] at this ⊢ <;> first | trivial | omega

/-- **The program prints the tags of the tokens of the evaluation expression**, at every record of the run whose
nodes below the content of its plane are distinct. -/
theorem privTagsP_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w) :
    (privTagsP CP EP KP dZP dLP clP legR).run r =
      ((plusFromT (fun k e => tagTm k (evalTemplate Cat Ev K (leg r) r (r.exprLegs K) k e)) 0 [] r.exprs).getD
        r.rootNode none).getD [] := by
  unfold privTagsP
  rw [Program.comp_run, optionGetD_run]
  congr 1
  refine templatesFold_run KP _ (fun legs i e => tagTm i (evalTemplate Cat Ev K (leg r) r legs i e))
    (fun legs i e => by rw [segRefs_tagTm]; exact segRefs_evalTemplate Cat Ev K (leg r) r legs i e)
    (fun legs legs' i e h => by rw [evalTemplate_congr Cat Ev K (leg r) r i e h]) r hinv hbelow ?_
  intro legsL i hi
  rw [tagTmP_run]
  have hI : xI.run (txOf (K.arity + 1) r legsL i r.exprs[i]) = i := by simp [xI, txOf]
  rw [hI, evalTemplateP_run CP EP KP dZP dLP clP legR (K.arity + 1) leg (by omega) r legsL i r.exprs[i]
    hinv.backward (fixedFits_of_runInv r hinv i hi) hleg hZ
    (fun t w he => hR i t w (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact he))]

/-- **The program prints the tags of the tokens of `D⁺`**, at every record of the run whose nodes below the content
of its plane are distinct. -/
theorem pubTagsP_run (r : Record) (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) :
    (pubTagsP CP KP legR).run r =
      ((plusFromT (fun k e => tagTm k (Cat.nodeTemplate r.program (leg r) K (r.exprLegs K) k e)) 0 [] r.exprs).getD
        r.rootNode none).getD [] := by
  unfold pubTagsP
  rw [Program.comp_run, optionGetD_run]
  congr 1
  refine templatesFold_run KP _ (fun legs i e => tagTm i (Cat.nodeTemplate r.program (leg r) K legs i e))
    (fun legs i e => by rw [segRefs_tagTm]; exact segRefs_nodeTemplate Cat r.program (leg r) K legs i e)
    (fun legs legs' i e h => by rw [nodeTemplate_congr Cat r.program (leg r) K i e h]) r hinv hbelow ?_
  intro legsL i hi
  rw [tagTmP_run]
  have hI : xI.run (txOf (K.arity + 1) r legsL i r.exprs[i]) = i := by simp [xI, txOf]
  rw [hI, templateP_run CP KP legR leg (K.arity + 1) (by omega) r legsL i r.exprs[i] hinv.backward
    (fixedFits_of_runInv r hinv i hi) hleg]

end Record

end SymPlGH.Paper.Section14Record
