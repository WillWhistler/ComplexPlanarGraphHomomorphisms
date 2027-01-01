module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandLitProg
public import SymPlGH.Paper.Section14RecordPlusEntrySiteRecord

/-!
# The site stream of a detached tree (Section 14.10; Lemma 14.37)

At a detached tree the sites of the comparison of `D⁺` with its evaluation are the island sites of its public
expression `c` and of its island core `c'` (`islandSitesB`). They are the literal stream of the island sites on the
output form (`islandSitesN`) of the local tensors of `c` and the decoders of `c'`, both read off the tokens
(`detSiteT`). The literal of a pair of sites is a program (`siteLitP`), so is the stream from the tokens of the two
expressions (`detSiteTP`, `detSiteTP_run`), and the stream reads as the sites (`optStream_detSiteT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record (CouponSignature)
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run subP
  subP_run optMapProgram optMapProgram_run)

variable {d : ℕ}

/-! ## The literal of a pair of sites -/

section Lit

variable {Z : Type} {eZ : BitEncoding Z}

/-- The numbers of optional labels. -/
def optFinValP (o : Program Z (Option (Fin d)) eZ (optionBitEncoding (finBitEncoding d))) :
    Program Z (Option ℕ) eZ (optionBitEncoding NB) :=
  castP (optionBitEncoding NB) o (fun z => (o.run z).map Fin.val) (fun z => by cases o.run z <;> rfl)

@[simp] theorem optFinValP_run (o : Program Z (Option (Fin d)) eZ (optionBitEncoding (finBitEncoding d))) (z : Z) :
    (optFinValP o).run z = (o.run z).map Fin.val := rfl

/-- The code of an optional number, as a program (`siteCode`). -/
def siteCodeP (o : Program Z (Option ℕ) eZ (optionBitEncoding NB)) : Program Z ℕ eZ NB :=
  optCase o 0 (addP (entProgram NB) (natProgram 1)) (natProgram 0)

@[simp] theorem siteCodeP_run (o : Program Z (Option ℕ) eZ (optionBitEncoding NB)) (z : Z) :
    (siteCodeP o).run z = siteCode (o.run z) := by
  rw [siteCodeP, optCase_run]
  cases o.run z <;> simp [siteCode, addP_run, natProgram_run, entProgram_run]

/-- A token of a stream of sites with its tag and its code. -/
def siteTokProgram (tag : ℕ) (c : Program Z ℕ eZ NB) : Program Z CToken eZ ctokenBits :=
  (constant eZ NB tag).fanout (c.fanout ((constant eZ PB (0, false)).fanout (constant eZ PB (0, false))))

@[simp] theorem siteTokProgram_run (tag : ℕ) (c : Program Z ℕ eZ NB) (z : Z) :
    (siteTokProgram tag c).run z = (tag, c.run z, (0, false), (0, false)) := by
  simp [siteTokProgram, constant_run]

/-- **The literal tokens of the sites of one pair**, as a program (`siteLit`). -/
def siteLitP (p : Program Z (List (Option ℕ) × List (Option (Fin d))) eZ
    (prodBitEncoding (listBitEncoding (optionBitEncoding NB)) (listBitEncoding (optionBitEncoding (finBitEncoding d))))) :
    Program Z (List CToken) eZ TB :=
  appP (mapWithProgram ((projectSecond _ _).comp p) (siteTokProgram 0 (siteCodeP (optFinValP (entProgram _)))))
    (mapWithProgram ((projectFirst _ _).comp p)
      (siteTokProgram 1 (siteCodeP (optMapProgram (entProgram _) (lengthProgram ((projectSecond _ _).comp (inProgram p)))
        (subP (projectSecond _ _) (projectFirst _ _)) 0 0))))

theorem siteLitP_run (p : Program Z (List (Option ℕ) × List (Option (Fin d))) eZ
    (prodBitEncoding (listBitEncoding (optionBitEncoding NB)) (listBitEncoding (optionBitEncoding (finBitEncoding d)))))
    (z : Z) : (siteLitP p).run z = siteLit (p.run z) := by
  simp only [siteLitP, appP_run, mapWithProgram_run, Program.comp_run, projectSecond_run, projectFirst_run, siteTokProgram_run,
    siteCodeP_run, optFinValP_run, entProgram_run, siteLit, encodeSites, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro o _ <;>
    cases o <;> simp [siteTok, optMapProgram_run, lengthProgram_run, subP_run, inProgram_run]

end Lit

/-! ## The stream of a detached tree -/

section Detached

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (fcN : ℕ → Bool) (c₁ : Fin d)

/-- **The stream of the sites of a detached tree**: the literal of the island sites on the output form of the local
tensors of its public expression and of the decoders of its island core. -/
def detSiteT (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)
    (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (t : RTree) (w : ℕ) : Option (List Seg) :=
  (Cat.nodePlus r.program leg K legs (fun _ => none) i (.detached t w)).bind fun c =>
    (evalIsland Cat Ev K leg r i t w).map fun c' =>
      [.inl (siteLit (islandSitesN fcN c₁ (unitsOf c) ((decoderUnits c').map fun p => (p.1.val, List.replicate p.2 false))))]

theorem segRefs_detSiteT (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)
    (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (t : RTree) (w : ℕ) :
    segRefs (detSiteT (d := d) Cat Ev K fcN c₁ leg r legs i t w) = [] := by
  unfold detSiteT
  cases Cat.nodePlus r.program leg K legs (fun _ => none) i (.detached t w) <;>
    cases evalIsland Cat Ev K leg r i t w <;> rfl

/-- **The stream of a detached tree reads as its sites** (`islandSitesB_eq_N`), the forced coupons `fc` read on their
numbers by `fcN`. -/
theorem optStream_detSiteT (fc : Fin P.R.signature.coupons → Bool) (hfc : ∀ k : Fin P.R.signature.coupons, fcN k.val = fc k)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)
    (legs : ℕ → Option (List Item × List Item)) (i : ℕ) (t : RTree) (w : ℕ) (envT : ℕ → Option (List CToken)) :
    OptStream (pairNodeSites Cat leg r.program (islandSitesB fc c₁) legs (fun _ => none)
        (Cat.nodePlus r.program leg K legs (fun _ => none) i (.detached t w))
        (evalIsland Cat Ev K leg r i t w) i (.detached t w))
      (assemble (detSiteT (d := d) Cat Ev K fcN c₁ leg r legs i t w) envT) := by
  intro p hp
  simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨c, hc, c', hc', rfl⟩ := hp
  refine ⟨_, ?_, streamOf_islandLit fc fcN hfc c₁ c c'⟩
  simp [detSiteT, hc, hc', assemble]

end Detached

/-! ## The stream of a detached tree as a program -/

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)
  (b : ℕ) (fcP : Program ℕ Bool NB BB) (c₁ : Fin d)

/-- The tokens of the first segment of a template. -/
def headSegToksP {Y : Type} {eY : BitEncoding Y} (g : Program Y (List Seg) eY (listBitEncoding segBits)) :
    Program Y (List CToken) eY TB :=
  (projectFirst TB NB).comp ((projectSecond BB _).comp ((injOutP segFieldsBits Seg.fields Seg.fields_injective).comp
    (getDP (natProgram 0) g (Sum.inl []))))

theorem headSegToksP_run {Y : Type} {eY : BitEncoding Y} (g : Program Y (List Seg) eY (listBitEncoding segBits))
    (y : Y) (t : List CToken) (h : g.run y = [Sum.inl t]) : (headSegToksP g).run y = t := by
  have hg : (getDP (natProgram 0) g (Sum.inl [])).run y = Sum.inl t := by simp [getDP_run, natProgram_run, h]
  change (Seg.fields ((getDP (natProgram 0) g (Sum.inl [])).run y)).2.1 = t
  rw [hg]
  rfl

/-- **The tokens of the public expression of a detached tree**, from its template (`detachedTP`). -/
def detPubTP : Program TX (Option (List CToken)) TXB OTB :=
  obindProgram (detachedTP CP KP legR b) [] ((optionSome TB).comp (headSegToksP (entProgram _)))

theorem detPubTP_run (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)
    (legsL : List (Option (List Item × List Item))) (i : ℕ) (t : RTree) (w : ℕ) (hb : Backward r.program)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens) :
    (detPubTP CP KP legR b).run (txOf b r legsL i (.detached t w)) =
      (Cat.nodePlus r.program (leg r) K legs env i (.detached t w)).map CExpr.tokens := by
  rw [detPubTP, obindProgram_run, detachedTP_run CP KP legR leg b r legsL i t w hb legs env hleg]
  cases Cat.nodePlus r.program (leg r) K legs env i (.detached t w) with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Option.bind_some, Program.comp_run, optionSome_run]
      rw [headSegToksP_run (entProgram _) _ x.tokens (by simp [entProgram_run])]

variable (privT : Program TX (Option (List CToken)) TXB OTB)

/-- **The stream of the sites of a detached tree**, as a program, from the tokens of its public expression and of
its island core (`privT`). -/
def detSiteTP : Program TX (Option (List Seg)) TXB TmB :=
  obindProgram (detPubTP CP KP legR b) [] <|
  obindProgram (inProgram (eA := TB) privT) [] <|
    litTP (siteLitP (islandSitesNP fcP (unitsTokP (inProgram (entProgram TB))) (decsTokP (entProgram TB)) c₁))

/-- **The program of the stream of a detached tree computes the stream** (`detSiteT`), when `privT` prints the
tokens of the island core. -/
theorem detSiteTP_run (Ev : EvalData (P := P)) (fcN : ℕ → Bool) (hfcP : ∀ k, fcP.run k = fcN k)
    (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record)
    (legsL : List (Option (List Item × List Item))) (i : ℕ) (t : RTree) (w : ℕ) (hb : Backward r.program)
    (legs : ℕ → Option (List Item × List Item))
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hpriv : privT.run (txOf b r legsL i (.detached t w)) = (evalIsland Cat Ev K (leg r) r i t w).map CExpr.tokens) :
    (detSiteTP CP KP legR b fcP c₁ privT).run (txOf b r legsL i (.detached t w)) =
      detSiteT (d := d) Cat Ev K fcN c₁ (leg r) r legs i t w := by
  rw [detSiteTP, obindProgram_run, detPubTP_run CP KP legR b leg r legsL i t w hb legs (fun _ => none) hleg]
  unfold detSiteT
  cases Cat.nodePlus r.program (leg r) K legs (fun _ => none) i (.detached t w) with
  | none => rfl
  | some c =>
      simp only [Option.map_some, Option.bind_some, obindProgram_run, inProgram_run, hpriv]
      cases evalIsland Cat Ev K (leg r) r i t w with
      | none => rfl
      | some c' =>
          simp only [Option.map_some, Option.bind_some, Program.comp_run, optionSome_run, singleProgram_run,
            segInlP_run, siteLitP_run]
          rw [islandSitesNP_run fcP fcN hfcP, unitsTokP_run _ c _ (by simp [entProgram_run, inProgram_run]),
            decsTokP_run _ c' _ (by simp [entProgram_run])]

end Prog

end SymPlGH.Paper.Section14Record
