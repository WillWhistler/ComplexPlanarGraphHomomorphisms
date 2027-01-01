module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveMoves

/-!
# Two expressions as one context with two fillings (Section 14.10; proof of Lemma 14.23)

Two expressions related off their sites (`Sited`) are the two fillings of one context (`SiteCtx`): its leaves are
subterms common to both, its holes carry a site of each (`fillL`, `fillR`, `exists_siteCtx`). The letters of the leaves
of the first filling are numbered from `o`, those of the second from `o'`; a letter of the first filling lies in a
common subterm or in a hole of the context, by its number.

Along the public flow the two fillings are matched hole by hole (`CtxMatch`): a common subterm read at the same
variables and turn slots, a hole on which the two flows agree, composites and tensor products of matched contexts.
A reading invariant along related expressions matches the context (`ctxMatch_of_readInv`), and a matched context
matches its fillings (`flowMatch_of_ctxMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Ctx

variable {n : ℕ} {S : CouponSignature n}

/-- **A context with holes**: common subterms, holes carrying a site of each of two expressions, composites and tensor
products. -/
inductive SiteCtx (S : CouponSignature n) : Type
  | leaf (c : CExpr S)
  | hole (d d' : CExpr S)
  | comp (f g : SiteCtx S)
  | tensor (f g : SiteCtx S)

/-- The first filling of a context. -/
def SiteCtx.fillL : SiteCtx S → CExpr S
  | .leaf c => c
  | .hole d _ => d
  | .comp f g => .comp f.fillL g.fillL
  | .tensor f g => .tensor f.fillL g.fillL

/-- The second filling of a context. -/
def SiteCtx.fillR : SiteCtx S → CExpr S
  | .leaf c => c
  | .hole _ d' => d'
  | .comp f g => .comp f.fillR g.fillR
  | .tensor f g => .tensor f.fillR g.fillR

/-- **The holes of a context carry sites.** -/
def SiteCtx.HolesOK (Site : CExpr S → CExpr S → Prop) : SiteCtx S → Prop
  | .leaf _ => True
  | .hole d d' => Site d d'
  | .comp f g => f.HolesOK Site ∧ g.HolesOK Site
  | .tensor f g => f.HolesOK Site ∧ g.HolesOK Site

/-- **Two expressions related off their sites are the two fillings of one context.** -/
theorem exists_siteCtx {Site : CExpr S → CExpr S → Prop} {c c' : CExpr S} (h : Sited Site c c') :
    ∃ K : SiteCtx S, K.fillL = c ∧ K.fillR = c' ∧ K.HolesOK Site := by
  induction h with
  | refl c => exact ⟨.leaf c, rfl, rfl, trivial⟩
  | comp _ _ ihf ihg =>
      obtain ⟨Kf, h1, h2, h3⟩ := ihf
      obtain ⟨Kg, h4, h5, h6⟩ := ihg
      exact ⟨.comp Kf Kg, by simp [SiteCtx.fillL, h1, h4], by simp [SiteCtx.fillR, h2, h5], h3, h6⟩
  | tensor _ _ ihf ihg =>
      obtain ⟨Kf, h1, h2, h3⟩ := ihf
      obtain ⟨Kg, h4, h5, h6⟩ := ihg
      exact ⟨.tensor Kf Kg, by simp [SiteCtx.fillL, h1, h4], by simp [SiteCtx.fillR, h2, h5], h3, h6⟩
  | site hs => exact ⟨.hole _ _, rfl, rfl, hs⟩

/-- The fillings of a context with holes carrying sites are related off their sites. -/
theorem SiteCtx.sited {Site : CExpr S → CExpr S → Prop} : ∀ K : SiteCtx S, K.HolesOK Site →
    Sited Site K.fillL K.fillR
  | .leaf c, _ => .refl c
  | .hole _ _, h => .site h
  | .comp f g, h => .comp (f.sited h.1) (g.sited h.2)
  | .tensor f g, h => .tensor (f.sited h.1) (g.sited h.2)

end Ctx

section Match

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (y y' t t' : List (Fin d))

/-- **A context matched along the public flow**: a common subterm agreeing off the sites read at the same variables
and turn slots, a hole on which the two flows agree, composites (not local tensors read at once) and tensor products of
matched contexts, as `FrameMatch`. -/
inductive CtxMatch : SiteCtx R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop
  | leaf {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
      (hy : (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c))
      (ht : (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c)) :
      CtxMatch (.leaf c) vb vb' tb tb' ρ σ
  | hole {e e' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (h : SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
      CtxMatch (.hole e e') vb vb' tb tb' ρ σ
  | comp {f g : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hor : (occReadNode carries f.fillL g.fillL || occReadLeg carries f.fillL g.fillL) = false)
      (hf : CtxMatch f vb vb' tb tb' ρ σ)
      (hg : CtxMatch g (vb + nVars f.fillL) (vb' + nVars f.fillR) (tb + nTurns X ws letterCup f.fillL)
        (tb' + nTurns X' ws' letterCup' f.fillR) ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f.fillL vb tb y t
          σ)) :
      CtxMatch (.comp f g) vb vb' tb tb' ρ σ
  | tensor {f g : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hf : CtxMatch f vb vb' tb tb' (permLift (outPC T X ws g.fillL) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g.fillL ((y.drop (vb + nVars f.fillL)).take (nVars g.fillL)) ρ)
          (permLift (inPC T X ws f.fillL) (permLift (outPC T X ws g.fillL) ρ)) (σ.take (inLen ws f.fillL))))
      (hg : CtxMatch g (vb + nVars f.fillL) (vb' + nVars f.fillR) (tb + nTurns X ws letterCup f.fillL)
        (tb' + nTurns X' ws' letterCup' f.fillR) ρ (σ.drop (inLen ws f.fillL))) :
      CtxMatch (.tensor f g) vb vb' tb tb' ρ σ

variable {T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t'}

/-- **A matched context matches its two fillings.** -/
theorem flowMatch_of_ctxMatch {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) :
    FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K.fillL
      K.fillR vb vb' tb tb' ρ σ := by
  induction h with
  | leaf hs hy ht => exact .same hs hy ht
  | hole h => exact .site h
  | comp hor _ _ ihf ihg => exact .comp hor ihf ihg
  | tensor _ _ ihf ihg => exact .tensor ihf ihg

/-- **A reading invariant along related expressions matches the context of their sites.** -/
theorem ctxMatch_of_readInv {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}
    {I : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop}
    (hI : ReadInv (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
      (carries := carries) (X := X) (X' := X') (ws := ws) (ws' := ws') (letterCup := letterCup)
      (letterCup' := letterCup') (tabF := tabF) (tabF' := tabF') (y := y) (y' := y') (t := t) (t' := t')
      (Site := Site) I) :
    ∀ (K : SiteCtx R₀.signature), K.HolesOK Site → ∀ {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      I K.fillL K.fillR vb vb' tb tb' ρ σ →
      CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
        vb vb' tb tb' ρ σ
  | .leaf c, _, _, _, _, _, _, _, hc => by
      obtain ⟨hs, hy, ht⟩ := hI.refl hc
      exact .leaf hs hy ht
  | .hole e e', hK, _, _, _, _, _, _, hc => by
      have h := hI.site hK hc
      exact .hole ⟨h.1, h.2.1, h.2.2.1⟩
  | .comp f g, hK, _, _, _, _, _, _, hc => by
      obtain ⟨hor, h1, h2⟩ := hI.comp (f.sited hK.1) (g.sited hK.2) hc
      exact .comp hor (ctxMatch_of_readInv hI f hK.1 h1) (ctxMatch_of_readInv hI g hK.2 h2)
  | .tensor f g, hK, _, _, _, _, _, _, hc => by
      obtain ⟨h1, h2⟩ := hI.tensor (f.sited hK.1) (g.sited hK.2) hc
      exact .tensor (ctxMatch_of_readInv hI f hK.1 h1) (ctxMatch_of_readInv hI g hK.2 h2)

end Match

section Letters

variable {n : ℕ} {S : CouponSignature n}

/-- **A letter of a common subterm of the context**, by the number `p` of its leaf in the first filling numbered from
`o`. -/
def SiteCtx.OffAt : SiteCtx S → ℕ → ℕ → Prop
  | .leaf c, o, p => o ≤ p ∧ p < o + leafCount c
  | .hole _ _, _, _ => False
  | .comp f g, o, p => f.OffAt o p ∨ g.OffAt (o + leafCount f.fillL) p
  | .tensor f g, o, p => f.OffAt o p ∨ g.OffAt (o + leafCount f.fillL) p

/-- **The number in the second filling of a leaf of a common subterm**, numbered from `o'`. -/
def SiteCtx.offMap : SiteCtx S → ℕ → ℕ → ℕ → ℕ
  | .leaf _, o, o', p => p - o + o'
  | .hole _ _, _, _, p => p
  | .comp f g, o, o', p => if p < o + leafCount f.fillL then f.offMap o o' p
      else g.offMap (o + leafCount f.fillL) (o' + leafCount f.fillR) p
  | .tensor f g, o, o', p => if p < o + leafCount f.fillL then f.offMap o o' p
      else g.offMap (o + leafCount f.fillL) (o' + leafCount f.fillR) p

theorem SiteCtx.OffAt.range : ∀ {K : SiteCtx S} {o p : ℕ}, K.OffAt o p → o ≤ p ∧ p < o + leafCount K.fillL
  | .leaf _, _, _, h => h
  | .hole _ _, _, _, h => h.elim
  | .comp f g, o, p, h => by
      rcases h with h | h
      · have := SiteCtx.OffAt.range h; simp only [SiteCtx.fillL, leafCount]; omega
      · have := SiteCtx.OffAt.range h; simp only [SiteCtx.fillL, leafCount]; omega
  | .tensor f g, o, p, h => by
      rcases h with h | h
      · have := SiteCtx.OffAt.range h; simp only [SiteCtx.fillL, leafCount]; omega
      · have := SiteCtx.OffAt.range h; simp only [SiteCtx.fillL, leafCount]; omega

end Letters

section Holes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A hole of a context** with the first variable `vbE`, `vbE'` of its two sites, the right lift `ρE` they are read
at along the public flow, and the numbers `oE`, `oE'` of their first leaves. -/
inductive CtxHole : SiteCtx R₀.signature → ℕ → ℕ → H → ℕ → ℕ →
    CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → H → ℕ → ℕ → Prop
  | here {e e' : CExpr R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} :
      CtxHole (.hole e e') vb vb' ρ o o' e e' vb vb' ρ o o'
  | compL {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
      {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} :
      CtxHole f vb vb' ρ o o' e e' vbE vbE' ρE oE oE' → CtxHole (.comp f g) vb vb' ρ o o' e e' vbE vbE' ρE oE oE'
  | compR {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
      {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} :
      CtxHole g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL) (o' + leafCount f.fillR) e e'
        vbE vbE' ρE oE oE' → CtxHole (.comp f g) vb vb' ρ o o' e e' vbE vbE' ρE oE oE'
  | tensorL {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
      {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} :
      CtxHole f vb vb' (permLift (outPC T X ws g.fillL) ρ) o o' e e' vbE vbE' ρE oE oE' →
        CtxHole (.tensor f g) vb vb' ρ o o' e e' vbE vbE' ρE oE oE'
  | tensorR {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
      {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} :
      CtxHole g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL) (o' + leafCount f.fillR) e e'
        vbE vbE' ρE oE oE' → CtxHole (.tensor f g) vb vb' ρ o o' e e' vbE vbE' ρE oE oE'

variable {T X ws}

theorem CtxHole.range {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    o ≤ oE ∧ oE + leafCount e ≤ o + leafCount K.fillL ∧ o' ≤ oE' ∧ oE' + leafCount e' ≤ o' + leafCount K.fillR := by
  induction h with
  | here => simp [SiteCtx.fillL, SiteCtx.fillR]
  | compL _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, leafCount]; omega
  | compR _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, leafCount]; omega
  | tensorL _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, leafCount]; omega
  | tensorR _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, leafCount]; omega

end Holes

section LeafLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

/-- **A letter of a common subterm of a matched context is off the sites** of its fillings (`FrameLeafIn`). -/
theorem leafIn_of_ctxMatch {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) :
    ∀ {o o' p : ℕ}, K.OffAt o p →
      FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K.fillL
        K.fillR vb vb' tb tb' ρ σ o o' p (K.offMap o o' p) := by
  induction h with
  | @leaf c vb vb' tb tb' ρ σ hs hy ht =>
      intro o o' p hp
      have := FrameLeafIn.same (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
        (carries := carries) (o := o) (o' := o') (ρ := ρ) (σ := σ) hs hy ht (show p - o < leafCount c by
          simp only [SiteCtx.OffAt] at hp; omega)
      simp only [SiteCtx.OffAt] at hp
      rw [show o + (p - o) = p by omega, show o' + (p - o) = p - o + o' by omega] at this
      exact this
  | hole _ => intro o o' p hp; exact hp.elim
  | @comp f g vb vb' tb tb' ρ σ hor hf hg ihf ihg =>
      intro o o' p hp
      rcases hp with hp | hp
      · have hr := hp.range
        have e : (SiteCtx.comp f g).offMap o o' p = f.offMap o o' p := by
          simp only [SiteCtx.offMap]; rw [if_pos hr.2]
        rw [e]
        exact .compL hor (ihf hp) (flowMatch_of_ctxMatch hg)
      · have hr := hp.range
        have e : (SiteCtx.comp f g).offMap o o' p =
            g.offMap (o + leafCount f.fillL) (o' + leafCount f.fillR) p := by
          simp only [SiteCtx.offMap]; rw [if_neg (by omega)]
        rw [e]
        exact .compR hor (flowMatch_of_ctxMatch hf) (ihg hp)
  | @tensor f g vb vb' tb tb' ρ σ hf hg ihf ihg =>
      intro o o' p hp
      rcases hp with hp | hp
      · have hr := hp.range
        have e : (SiteCtx.tensor f g).offMap o o' p = f.offMap o o' p := by
          simp only [SiteCtx.offMap]; rw [if_pos hr.2]
        rw [e]
        exact .tensorL (ihf hp) (flowMatch_of_ctxMatch hg)
      · have hr := hp.range
        have e : (SiteCtx.tensor f g).offMap o o' p =
            g.offMap (o + leafCount f.fillL) (o' + leafCount f.fillR) p := by
          simp only [SiteCtx.offMap]; rw [if_neg (by omega)]
        rw [e]
        exact .tensorR (flowMatch_of_ctxMatch hf) (ihg hp)

end LeafLetters

section HoleLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **A letter of the source of a matched context at the source of a hole** is the letter at the same place of the
source of its site, the corresponding letter of the second filling is the letter at that place of the second site,
and the two letters are moved alike down to the hole, then by their sites. -/
theorem src_ctxHole {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' : ℕ}
    {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ →
    ∀ (k : ℕ) (z : (ℕ × ℕ) × Bool), (runSrc ws K.fillL o)[k]? = some z → oE ≤ z.1.1 → z.1.1 < oE + leafCount e →
      ∃ j, (runSrc ws e oE)[j]? = some z ∧
        ((runSrc ws' K.fillR o')[k]?).map Prod.fst = ((runSrc ws' e' oE')[j]?).map Prod.fst ∧
        ∃ A, srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL vb y k =
            A ++ srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE e vbE y j ∧
          srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR vb' y' k =
            A ++ srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρE e' vbE' y' j := by
  induction hH generalizing tb tb' σ with
  | here => exact fun _ k z hz _ _ => ⟨k, hz, rfl, [], rfl, rfl⟩
  | @compL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' _ ih =>
      intro hM k z hz h1 h2
      cases hM with
      | comp hor hf hg =>
          obtain ⟨j, hj, hj', A, hA, hA'⟩ := ih hf k z hz h1 h2
          exact ⟨j, hj, hj', A, hA, hA'⟩
  | @compR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hH ih =>
      intro hM k z hz h1 h2
      have hr := hH.range
      have := runSrc_range ws f.fillL o z (List.mem_of_getElem? hz)
      omega
  | @tensorL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hH ih =>
      intro hM k z hz h1 h2
      cases hM with
      | tensor hf hg =>
          have hr := hH.range
          have hkl : k < (runSrc ws f.fillL o).length := by
            by_contra hc
            simp only [SiteCtx.fillL, runSrc] at hz
            rw [List.getElem?_append_right (by omega)] at hz
            have := runSrc_range ws g.fillL _ z (List.mem_of_getElem? hz)
            omega
          simp only [SiteCtx.fillL, runSrc] at hz
          rw [List.getElem?_append_left hkl] at hz
          obtain ⟨j, hj, hj', A, hA, hA'⟩ := ih hf k z hz h1 h2
          have hFM := flowMatch_of_ctxMatch hf
          have hGM := flowMatch_of_ctxMatch hg
          obtain ⟨hfi, -⟩ := letters_frameMatch hlo hFM
          obtain ⟨-, hgo⟩ := letters_frameMatch hlo hGM
          have hlen : inLen ws' f.fillR = inLen ws f.fillL := by
            rw [← length_inLettersC X', ← length_inLettersC X, hfi]
          have hk1 : k < inLen ws f.fillL := by rw [← length_runSrc ws f.fillL o]; exact hkl
          have hl' : (runSrc ws' f.fillR o').length = (runSrc ws f.fillL o).length :=
            (length_runTgt_smatch (smatch_of_flowMatch hFM) o o').2
          have hin : inPC T X' ws' f.fillR = inPC T X ws f.fillL := by simp only [inPC, hfi]
          have hout : outPC T X' ws' g.fillR = outPC T X ws g.fillL := by simp only [outPC, hgo]
          have htop := topCL_frameMatch hlo hGM
          refine ⟨j, hj, ?_, (topCL code act (inPC T X ws) (outPC T X ws) g.fillL
            ((y.drop (vb + nVars f.fillL)).take (nVars g.fillL)) ρ, (T.word (inLettersC X ws f.fillL)
              (permLift (inPC T X ws f.fillL) (permLift (outPC T X ws g.fillL) ρ)))[k]?) :: A, ?_, ?_⟩
          · simp only [SiteCtx.fillR, runSrc]
            rw [List.getElem?_append_left (by omega)]
            exact hj'
          · simp only [SiteCtx.fillL, srcMoves, hk1, ↓reduceIte, hA, List.cons_append]
          · simp only [SiteCtx.fillR, srcMoves, hlen, hk1, ↓reduceIte, htop, hfi, hin, hout]
            rw [hA']
            rfl
  | @tensorR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hH ih =>
      intro hM k z hz h1 h2
      cases hM with
      | tensor hf hg =>
          have hr := hH.range
          have hkl : (runSrc ws f.fillL o).length ≤ k := by
            by_contra hc
            simp only [SiteCtx.fillL, runSrc] at hz
            rw [List.getElem?_append_left (by omega)] at hz
            have := runSrc_range ws f.fillL o z (List.mem_of_getElem? hz)
            omega
          simp only [SiteCtx.fillL, runSrc] at hz
          rw [List.getElem?_append_right hkl] at hz
          obtain ⟨j, hj, hj', A, hA, hA'⟩ := ih hg _ z hz h1 h2
          have hFM := flowMatch_of_ctxMatch hf
          obtain ⟨hfi, -⟩ := letters_frameMatch hlo hFM
          have hlen : inLen ws' f.fillR = inLen ws f.fillL := by
            rw [← length_inLettersC X', ← length_inLettersC X, hfi]
          have hl' : (runSrc ws' f.fillR o').length = (runSrc ws f.fillL o).length :=
            (length_runTgt_smatch (smatch_of_flowMatch hFM) o o').2
          have hk1 : ¬ k < inLen ws f.fillL := by rw [← length_runSrc ws f.fillL o]; omega
          have hrs : (runSrc ws f.fillL o).length = inLen ws f.fillL := length_runSrc ws f.fillL o
          refine ⟨j, hj, ?_, A, ?_, ?_⟩
          · simp only [SiteCtx.fillR, runSrc]
            rw [List.getElem?_append_right (by omega), hl']
            exact hj'
          · simp only [SiteCtx.fillL, srcMoves, hk1, ↓reduceIte]
            rw [← hrs]
            exact hA
          · simp only [SiteCtx.fillR, srcMoves, hlen, hk1, ↓reduceIte]
            rw [← hrs]
            exact hA'

/-- **A letter of the target of a matched context at the target of a hole** is the letter at the same place of the
target of its site, and the corresponding letter of the second filling the letter at that place of the second site. -/
theorem tgt_ctxHole {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' : ℕ}
    {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ →
    ∀ (k : ℕ) (z : (ℕ × ℕ) × Bool), (runTgt ws K.fillL o)[k]? = some z → oE ≤ z.1.1 → z.1.1 < oE + leafCount e →
      ∃ j : ℕ, (runTgt ws e oE)[j]? = some z ∧
        ((runTgt ws' K.fillR o')[k]?).map Prod.fst = ((runTgt ws' e' oE')[j]?).map Prod.fst := by
  induction hH generalizing tb tb' σ with
  | here => exact fun _ (k : ℕ) (z : (ℕ × ℕ) × Bool) hz _ _ => ⟨k, hz, rfl⟩
  | @compL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hH ih =>
      intro hM k z hz h1 h2
      have hr := hH.range
      simp only [SiteCtx.fillL, runTgt] at hz
      have := runTgt_range ws g.fillL _ z (List.mem_of_getElem? hz)
      omega
  | @compR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' _ ih =>
      intro hM k z hz h1 h2
      cases hM with
      | comp hor hf hg => exact ih hg k z hz h1 h2
  | @tensorL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hH ih =>
      intro hM k z hz h1 h2
      cases hM with
      | tensor hf hg =>
          have hr := hH.range
          have hkl : k < (runTgt ws f.fillL o).length := by
            by_contra hc
            simp only [SiteCtx.fillL, runTgt] at hz
            rw [List.getElem?_append_right (by omega)] at hz
            have := runTgt_range ws g.fillL _ z (List.mem_of_getElem? hz)
            omega
          simp only [SiteCtx.fillL, runTgt] at hz
          rw [List.getElem?_append_left hkl] at hz
          obtain ⟨j, hj, hj'⟩ := ih hf k z hz h1 h2
          have hl' : (runTgt ws' f.fillR o').length = (runTgt ws f.fillL o).length :=
            (length_runTgt_smatch (smatch_of_flowMatch (flowMatch_of_ctxMatch hf)) o o').1
          refine ⟨j, hj, ?_⟩
          simp only [SiteCtx.fillR, runTgt]
          rw [List.getElem?_append_left (by omega)]
          exact hj'
  | @tensorR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hH ih =>
      intro hM k z hz h1 h2
      cases hM with
      | tensor hf hg =>
          have hr := hH.range
          have hkl : (runTgt ws f.fillL o).length ≤ k := by
            by_contra hc
            simp only [SiteCtx.fillL, runTgt] at hz
            rw [List.getElem?_append_left (by omega)] at hz
            have := runTgt_range ws f.fillL o z (List.mem_of_getElem? hz)
            omega
          simp only [SiteCtx.fillL, runTgt] at hz
          rw [List.getElem?_append_right hkl] at hz
          obtain ⟨j, hj, hj'⟩ := ih hg _ z hz h1 h2
          have hl' : (runTgt ws' f.fillR o').length = (runTgt ws f.fillL o).length :=
            (length_runTgt_smatch (smatch_of_flowMatch (flowMatch_of_ctxMatch hf)) o o').1
          refine ⟨j, hj, ?_⟩
          simp only [SiteCtx.fillR, runTgt]
          rw [List.getElem?_append_right (by omega), hl']
          exact hj'

end HoleLetters

section Corr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram) (y y' : List (Fin d))

/-- **Corresponding letters of the targets** of the two fillings of a context: a letter of a common subterm and its
letter in the second filling; a letter of the target of a hole and the letter at the same place of the target of its
second site. -/
def TgtCorr (K : SiteCtx R₀.signature) (vb vb' : ℕ) (ρ : H) (o o' : ℕ) (x x' : ℕ × ℕ) : Prop :=
  (K.OffAt o x.1 → x' = (K.offMap o o' x.1, x.2)) ∧
  ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
    CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' → oE ≤ x.1 → x.1 < oE + leafCount e →
    ∃ j : ℕ, ((runTgt ws e oE)[j]?).map Prod.fst = some x ∧ ((runTgt ws' e' oE')[j]?).map Prod.fst = some x'

/-- **Corresponding letters of the sources with their moves**: a letter of a common subterm and its letter in the
second filling, moved alike; a letter of the source of a hole and the letter at the same place of the source of its
second site, moved alike down to the hole and then by their sites. -/
def SrcCorr (K : SiteCtx R₀.signature) (vb vb' : ℕ) (ρ : H) (o o' : ℕ) (z z' : ℕ × ℕ)
    (mp mp' : List (RT.Perms × Option (Fin RT.letters))) : Prop :=
  (K.OffAt o z.1 → z' = (K.offMap o o' z.1, z.2) ∧ mp' = mp) ∧
  ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
    CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' → oE ≤ z.1 → z.1 < oE + leafCount e →
    ∃ (j : ℕ) (A : List (RT.Perms × Option (Fin RT.letters))),
      ((runSrc ws e oE)[j]?).map Prod.fst = some z ∧ ((runSrc ws' e' oE')[j]?).map Prod.fst = some z' ∧
      mp = A ++ srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE e vbE y j ∧
      mp' = A ++ srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρE e' vbE' y' j

variable {T code act X X' ws ws' y y'}

theorem tgtCorr_compL {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {x x' : ℕ × ℕ}
    (h : TgtCorr T X ws ws' f vb vb' ρ o o' x x') (hx : x.1 < o + leafCount f.fillL) :
    TgtCorr T X ws ws' (.comp f g) vb vb' ρ o o' x x' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · simp only [SiteCtx.offMap, if_pos hx]; exact h.1 hp
    · have := hp.range; omega
  · cases hH with
    | compL hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2
    | compR hH => have := hH.range; omega

theorem tgtCorr_compR {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {x x' : ℕ × ℕ}
    (h : TgtCorr T X ws ws' g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
      (o' + leafCount f.fillR) x x') (hx : o + leafCount f.fillL ≤ x.1) :
    TgtCorr T X ws ws' (.comp f g) vb vb' ρ o o' x x' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · have := hp.range; omega
    · simp only [SiteCtx.offMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]; exact h.1 hp
  · cases hH with
    | compL hH => have := hH.range; omega
    | compR hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2

theorem tgtCorr_tensorL {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {x x' : ℕ × ℕ}
    (h : TgtCorr T X ws ws' f vb vb' (permLift (outPC T X ws g.fillL) ρ) o o' x x')
    (hx : x.1 < o + leafCount f.fillL) : TgtCorr T X ws ws' (.tensor f g) vb vb' ρ o o' x x' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · simp only [SiteCtx.offMap, if_pos hx]; exact h.1 hp
    · have := hp.range; omega
  · cases hH with
    | tensorL hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2
    | tensorR hH => have := hH.range; omega

theorem tgtCorr_tensorR {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {x x' : ℕ × ℕ}
    (h : TgtCorr T X ws ws' g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
      (o' + leafCount f.fillR) x x') (hx : o + leafCount f.fillL ≤ x.1) :
    TgtCorr T X ws ws' (.tensor f g) vb vb' ρ o o' x x' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · have := hp.range; omega
    · simp only [SiteCtx.offMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]; exact h.1 hp
  · cases hH with
    | tensorL hH => have := hH.range; omega
    | tensorR hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2

theorem srcCorr_compL {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {z z' : ℕ × ℕ}
    {mp mp' : List (RT.Perms × Option (Fin RT.letters))}
    (h : SrcCorr T code act X X' ws ws' y y' f vb vb' ρ o o' z z' mp mp') (hz : z.1 < o + leafCount f.fillL) :
    SrcCorr T code act X X' ws ws' y y' (.comp f g) vb vb' ρ o o' z z' mp mp' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · simp only [SiteCtx.offMap, if_pos hz]; exact h.1 hp
    · have := hp.range; omega
  · cases hH with
    | compL hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2
    | compR hH => have := hH.range; omega

theorem srcCorr_compR {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {z z' : ℕ × ℕ}
    {mp mp' : List (RT.Perms × Option (Fin RT.letters))}
    (h : SrcCorr T code act X X' ws ws' y y' g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
      (o' + leafCount f.fillR) z z' mp mp') (hz : o + leafCount f.fillL ≤ z.1) :
    SrcCorr T code act X X' ws ws' y y' (.comp f g) vb vb' ρ o o' z z' mp mp' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · have := hp.range; omega
    · simp only [SiteCtx.offMap, if_neg (show ¬ z.1 < o + leafCount f.fillL by omega)]; exact h.1 hp
  · cases hH with
    | compL hH => have := hH.range; omega
    | compR hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2

theorem srcCorr_tensorL {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {z z' : ℕ × ℕ}
    {mp mp' : List (RT.Perms × Option (Fin RT.letters))}
    (h : SrcCorr T code act X X' ws ws' y y' f vb vb' (permLift (outPC T X ws g.fillL) ρ) o o' z z' mp mp')
    (hz : z.1 < o + leafCount f.fillL) :
    SrcCorr T code act X X' ws ws' y y' (.tensor f g) vb vb' ρ o o' z z' mp mp' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · simp only [SiteCtx.offMap, if_pos hz]; exact h.1 hp
    · have := hp.range; omega
  · cases hH with
    | tensorL hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2
    | tensorR hH => have := hH.range; omega

theorem srcCorr_tensorR {f g : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {z z' : ℕ × ℕ}
    {mp mp' : List (RT.Perms × Option (Fin RT.letters))}
    (h : SrcCorr T code act X X' ws ws' y y' g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
      (o' + leafCount f.fillR) z z' mp mp') (hz : o + leafCount f.fillL ≤ z.1) :
    SrcCorr T code act X X' ws ws' y y' (.tensor f g) vb vb' ρ o o' z z' mp mp' := by
  refine ⟨fun hp => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 => ?_⟩
  · rcases hp with hp | hp
    · have := hp.range; omega
    · simp only [SiteCtx.offMap, if_neg (show ¬ z.1 < o + leafCount f.fillL by omega)]; exact h.1 hp
  · cases hH with
    | tensorL hH => have := hH.range; omega
    | tensorR hH => exact h.2 e e' vbE vbE' ρE oE oE' hH h1 h2

end Corr

end SymPlGH.Paper.Section14Record
