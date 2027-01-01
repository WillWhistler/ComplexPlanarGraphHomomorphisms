module

public import SymPlGH.Paper.Section14RecordPlusEntryDetachedSites
public import SymPlGH.Paper.Section14RecordPlusEvalIslandPrinter

/-!
# The sites of the comparison of `D⁺` with its evaluation, printed (Section 14.10; Lemma 14.37)

The program of the site stream of a record (`rSrcP`, `rForcedP`) with the stream of a detached tree printed from the
tokens of its public expression and of its island core (`detSiteTP` at `islandTP`) reads the sources and the forced
labels of the sites of the joint recursion at the root (`rSites_printed`), when the pieces at the legs, the labels of
the closures and the labels and strings of the listed readouts are read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB PB)

variable {d : ℕ} {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)
  (fcP : Program ℕ Bool NB BB) (c₁ : Fin d)

/-- **The printed sites of a record**: where the joint recursion has sites at the root, the program of the site stream
with the printed streams of the detached trees reads them. -/
theorem rSites_printed (fc : Fin P.R.signature.coupons → Bool) (fcN : ℕ → Bool)
    (hfc : ∀ k : Fin P.R.signature.coupons, fcN k.val = fc k) (hfcP : ∀ k, fcP.run k = fcN k)
    (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record) (hinv : RunInv K r)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), r) = (leg r i j o a).tokens)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
    (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w)
    {p : List (Option ℕ) × List (Option (Fin d))}
    (hp : (jointFrom Cat Ev K (leg r) (islandSitesB fc c₁) r (r.exprLegs K) 0 ([], [], []) r.exprs).2.2.getD
      r.rootNode none = some p) :
    (rSrcP (d := d) CP legR (detSiteTP CP KP legR (K.arity + 1) fcP c₁ (islandTP CP EP KP dZP dLP clP legR))
        (K.arity + 1) KP).run r = p.1 ∧
      (rForcedP (d := d) CP legR (detSiteTP CP KP legR (K.arity + 1) fcP c₁ (islandTP CP EP KP dZP dLP clP legR))
        (K.arity + 1) KP).run r = p.2 :=
  rSites_run CP legR _ KP leg (fun r i t w => detSiteT (d := d) Cat Ev K fcN c₁ (leg r) r (r.exprLegs K) i t w) Ev
    (islandSitesB fc c₁) r hinv hbelow hleg
    (fun legsL i t w hi => detSiteTP_run CP KP legR (K.arity + 1) fcP c₁ _ Ev fcN hfcP leg r legsL i t w
      hinv.backward (r.exprLegs K) hleg (islandTP_run CP EP KP dZP dLP clP legR (K.arity + 1) leg r legsL i t w hleg hZ
        (hR i t w hi)))
    (fun i t w => segRefs_detSiteT Cat Ev K fcN c₁ (leg r) r (r.exprLegs K) i t w)
    (fun i t w envT => optStream_detSiteT Cat Ev K fcN c₁ fc hfc (leg r) r (r.exprLegs K) i t w envT) hp

end SymPlGH.Paper.Section14Record
