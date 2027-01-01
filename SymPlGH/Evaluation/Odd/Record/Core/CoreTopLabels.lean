module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLabels

/-!
# The top labels of the second arms at the word subdivisions of the island cores

Lemma 14.36 (the decoration clause: the output class of the left outer identity
of a word subdivision is the union over the values `k` of the top label of the second arm of the fibre `{τ = k}` with
the table at the member `k`), Lemma 14.36 (the direction fibres are fibres of the top labels), with
the quotient lemma of
Lemma 12.4; read in the labelled frame of Lemma 13.25.

At every word subdivision of the walk of a core one label reads the top label of the tensor product of its child and
its right outer identity, at the right lift of the visit. Its descriptor names the root token of the core, the token of
the word subdivision and the right lift of the visit (`coreTopDescs`), listed for the visited cores in the order of
their root tokens as programs (`coreTopDescsProgram`, `topDescsP`, with their run lemmas). The labels of the descriptors read
inside the blocks are extended by these labels after the others (`withTops`); a label of the extension is that of its
descriptor (`withTops_labelsLab`), and the descriptors and the labels of the others are kept (`withTops_dirP_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (SubAt rootAt)

/-! ## The descriptors of the top labels -/

section Descs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) (kindAt : ℕ → ℕ)

/-- **The descriptors of the top labels of a core** `(p, U, a, ρ)`: the word subdivisions of its walk (the kind code
`2`) at their root tokens, with the right lift of the visit. -/
def coreTopDescs (x : ℕ × CExpr S × ℕ × H) : List (ℕ × ℕ × H) :=
  (coreVisitSites inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2).flatMap fun ts =>
    if kindAt ts.1 = 2 then [(x.1, ts.1, ts.2.1)] else []

end Descs

section DescPrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

/-- The bits of a descriptor of a top label: the root token of its core, the token of its word subdivision and the
right lift of the visit. -/
abbrev topDescBits (H : Type) [Fintype H] : BitEncoding (ℕ × ℕ × H) :=
  prodBitEncoding NB (prodBitEncoding NB (liftBits H))

/-- The descriptor of the top label of the visit at the token `a + i` of a core: at a token with a site and the kind
code `2`, the root token of the core, the token and the right lift of the site; nothing otherwise. -/
def visitTopProgram : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (List (ℕ × ℕ × H))
    (prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)) (listBitEncoding (topDescBits H)) :=
  let I := prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)
  let iP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := projectFirst _ _
  let xeP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ((ℕ × ℕ × ℕ × H) × E) I (prodBitEncoding (coreDataBits H) eE) :=
    projectSecond _ _
  let pP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := (projectFirst _ _).comp ((projectFirst _ _).comp xeP)
  let aP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp xeP))
  let eP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) E I eE := (projectSecond _ _).comp xeP
  let tP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := EvenProg.addP aP iP
  let stP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (Option (H × H)) I (optionBitEncoding (liftPairBits H)) :=
    EvenProg.getDP iP ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).comp xeP) none
  let testP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) Bool I BB :=
    EvenProg.andBP ((optionIsSome (liftPairBits H)).comp stP) (EvenProg.isNatProgram (kindP.comp (eP.fanout tP)) 2)
  let ρP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) H I (liftBits H) :=
    (projectFirst _ _).comp ((optionGetD (liftPairBits H) (1, 1)).comp stP)
  ifProgram testP (EvenProg.singleProgram (pP.fanout (tP.fanout ρP))) (constant _ _ [])

/-- The top visit program computes the visit. -/
theorem visitTopProgram_run (i : ℕ) (x : ℕ × ℕ × ℕ × H) (e : E) :
    (visitTopProgram eE eA toksP tagP startP inPtP outPtP islCP kindP).run (i, (x, e)) =
      if ((((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (x, e)).getD i none).isSome &&
          decide (kindP.run (e, x.2.1 + i) = 2)) = true then
        [(x.1, x.2.1 + i, ((((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (x, e)).getD i none).getD
          (1, 1)).1)]
      else [] := by
  simp only [visitTopProgram, ifProgram_run, EvenProg.andBP_run, EvenProg.isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, optionIsSome_run, EvenProg.getDP_run, EvenProg.addP_run, constant_run,
    EvenProg.singleProgram_run, optionGetD_run]

/-- **The descriptors of the top labels of a core, as a program.** -/
def coreTopDescsProgram : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × ℕ × H)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (topDescBits H)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram
    ((EvenProg.rangeOfProgram (optionBitEncoding (liftPairBits H))).comp
      (coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP))
    (visitTopProgram eE eA toksP tagP startP inPtP outPtP islCP kindP)

/-- **The program of the descriptors of the top labels of a core gives them** (`coreTopDescs`). -/
theorem coreTopDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (islC : CExpr S → Bool) (e : E) (p : ℕ) (U : CExpr S) (a w : ℕ) (ρ : H)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U a w)
    (hlen : a + U.tokens.length ≤ (toksP.run e).length) :
    (coreTopDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP).run ((p, a, U.tokens.length, ρ), e) =
      coreTopDescs inProgram outP carries islC (fun t => kindP.run (e, t)) (p, U, a, ρ) := by
  have hs := coreSitesAtProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP inProgram outP carries islC e U a w p ρ Ht hlen
  simp only [coreTopDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run, visitTopProgram_run, hs, length_tokenSitesOf, coreTopDescs, coreVisitSites]
  rw [flatMap_filterMap_eq]
  refine List.flatMap_congr fun i _ => ?_
  rcases (tokenSitesOf inProgram outP carries islC U ρ 1).getD i none with _ | ⟨ρt, st⟩
  · simp
  · simp

end DescPrograms

section DescKeys

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island islC : CExpr S → Bool) (kindAt : ℕ → ℕ)

/-- **The descriptors of the top labels of a visited core lie among those of the visited cores.** -/
theorem mem_topDescs {c : CExpr S} {ρ₀ σ₀ : H} {y : ℕ × CExpr S × ℕ × H}
    (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) {d : ℕ × ℕ × H}
    (hd : d ∈ coreTopDescs inProgram outP carries islC kindAt y) :
    d ∈ (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap (coreTopDescs inProgram outP carries islC kindAt) :=
  List.mem_flatMap.mpr ⟨y, hy, hd⟩

end DescKeys

/-! ## The labels with the top labels -/

section TopLabels

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ T : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} {eT : BitEncoding T} (Lb : DescLabels bits q r arity eΔ eΘ)
  (tP : Program Context (List T) bits (listBitEncoding eT))
  (topLab : (x : Context) → T → (Fin (arity x) → Fin q) → Fin r)
  (topQ : Program ((Context × T) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits eT) (listBitEncoding (finBitEncoding q))) (finBitEncoding r))
  (topRead : ∀ x t (a : Fin (arity x) → Fin q), topQ.run ((x, t), List.ofFn a) = topLab x t a) (tD : T)

/-- A descriptor read inside the blocks, as a descriptor of the extension. -/
def oldDirProgram : Program Θ (Θ × Option T) eΘ (prodBitEncoding eΘ (optionBitEncoding eT)) :=
  (Program.identity eΘ).fanout (constant _ (optionBitEncoding eT) none)

/-- A descriptor of a top label, as a descriptor of the extension. -/
def topDirProgram (θ : Θ) : Program T (Θ × Option T) eT (prodBitEncoding eΘ (optionBitEncoding eT)) :=
  (constant _ eΘ θ).fanout (optionSome eT)

/-- The old direction program returns its input with no top label. -/
@[simp] theorem oldDirProgram_run (θ : Θ) : (oldDirProgram (eΘ := eΘ) (eT := eT)).run θ = (θ, none) := by
  simp [oldDirProgram, Program.identity]

/-- The top direction program returns its input with the top label `t`. -/
@[simp] theorem topDirProgram_run (θ : Θ) (t : T) : (topDirProgram (eΘ := eΘ) (eT := eT) θ).run t = (θ, some t) := by
  simp [topDirProgram]

end TopLabels

end SymPlGH.Evaluation.Odd.Record
