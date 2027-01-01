module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLabels

/-!
# The readings of the input letter and of the closure of an island core at the route

Lemma 14.36 (at an island core the support of the enlarged root row `u_c` is read off the input letter of the core and
the bounded data of its closure), Lemma 14.37, at the lifts of the letters, with Lemma 12.4.

The first two read descriptors of a core are its input letter at its root token and its closure at the root token of
the closure (`coreReadDescs`, `mem_coreReadDescs_head`); among the labels they lie at the places of their tokens
(`coreHead_places`). At the route the program of the letters of the input of a core is the program of the selected
words of the frames (`routeInLP`), read at the root token of the core, where the visit frames hold the frame of the
core with its input selection (`routeCore_root_sv`); the frame of the closure, read by the probe evaluator, holds the
offset of the core (`routeCore_closure_off`). So the label of the input letter is the code of the value of the letter
(`routeKqIn`), and the label of the closure is the code of the value of its turn tuple at the offset of the core
(`routeKqCl`). The input letter of a core is the one letter of its input selection (`coreInLetter`,
`den_coreInLetter`), and the selected word of one slot at a lift is its typed slot (`selWord_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)

section Places

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) {Ξ : Type} (kindAt : ℕ → ℕ)
  (shapeAt : ℕ → H → Ξ) (ξIn : Ξ)

/-- The input letter and the closure of a core are read descriptors of the core. -/
theorem mem_coreReadDescs_head (y : ℕ × CExpr S × ℕ × H) :
    (y.1, y.1, ξIn) ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y ∧
      (y.1, y.2.2.1 - 1, shapeAt (y.2.2.1 - 1) y.2.2.2) ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y :=
  ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- **The shapes of the readings of a core**: the shape of the input letter at the root token `pc` of the core, the
shape of the token elsewhere. -/
def coreHeadShape (pc : ℕ) (shape : ℕ → Ξ) (t : ℕ) : Ξ := if t = pc then ξIn else shape t

theorem coreHeadShape_root (pc : ℕ) (shape : ℕ → Ξ) : coreHeadShape ξIn pc shape pc = ξIn := by
  simp [coreHeadShape]

theorem coreHeadShape_of_ne {pc t : ℕ} (shape : ℕ → Ξ) (h : t ≠ pc) : coreHeadShape ξIn pc shape t = shape t := by
  simp [coreHeadShape, h]

end Places

section HeadPlaces

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {inProgram outP : CExpr S → H}
  {carries : Fin S.coupons → Bool} {island islC : CExpr S → Bool} {Ξ : Type} {kindAt : ℕ → ℕ}
  {shapeAt : ℕ → H → Ξ} {ξIn : Ξ}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {eΞ : BitEncoding Ξ} {Θ : Type}
  {eΘ : BitEncoding Θ} (Lb : DescLabels bits q r arity (readDescBits eΞ) eΘ)
  (sP : Program Context (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) (stripLab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (stripQ : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (stripRead : ∀ x p (a : Fin (arity x) → Fin q), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)

/-- **The places of the read descriptors of a visited core among the labels** (Lemma 12.4): with the read
descriptors of the visited cores followed by the readings of the word subdivisions, at the place of the tokens of a
read descriptor of a visited core lies the descriptor, its values are the codes of its shape, and its label is the
label of the descriptor. -/
theorem coreHead_places (x : Context) (c : CExpr S) (ρ₀ σ₀ : H)
    (hread : Lb.readP.run x = (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
      (coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn))
    (codes : Ξ → List (Fin r)) (hvals : ∀ dsc, Lb.valsProgram.run dsc = codes dsc.2.2)
    {y : ℕ × CExpr S × ℕ × H} (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) :
    ∀ (t : ℕ) (ξt : Ξ), (y.1, t, ξt) ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y →
      ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x)[descPos
          ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x) y.1 t]? = some (y.1, t, (ξt, none)) ∧
        (withStrips Lb sP valsS stripLab stripQ stripRead).valsProgram.run (y.1, t, (ξt, none)) = codes ξt ∧
        ∀ a, (withStrips Lb sP valsS stripLab stripQ stripRead).labR x (y.1, t, (ξt, none)) a =
          Lb.labR x (y.1, t, ξt) a := by
  intro t ξt hm
  have hnd := readDescs_keys_nodup inProgram outP carries island islC kindAt shapeAt ξIn c ρ₀ σ₀
  have hm' := mem_readDescs inProgram outP carries island islC kindAt shapeAt ξIn hy hm
  refine ⟨?_, ?_, fun a => rfl⟩
  · rw [withStrips_readP_run, hread]
    exact EvenProg.descPos_withStrips hnd (sP.run x) hm'
  · simp [withStrips, hvals]

/-- **A head reading of a visited core in the form of the readings of the block of the core** (the fields `hposIn`
and `hposCl` of the data of the block): at the place of the tokens `(y.1, t)` of a read descriptor of shape `ξt` of a
visited core lies a descriptor whose values are the codes of `ξt` and whose label on the domain is the value `val`,
when the label of the descriptor is. -/
theorem coreHead_pos (x : Context) (c : CExpr S) (ρ₀ σ₀ : H)
    (hread : Lb.readP.run x = (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
      (coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn))
    (codes : Ξ → List (Fin r)) (hvals : ∀ dsc, Lb.valsProgram.run dsc = codes dsc.2.2)
    {y : ℕ × CExpr S × ℕ × H} (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) (t : ℕ) (ξt : Ξ)
    (hm : (y.1, t, ξt) ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y)
    (D : (Fin (arity x) → Fin q) → Prop) (val : (Fin (arity x) → Fin q) → ℕ)
    (hlab : ∀ z, D z → (Lb.labR x (y.1, t, ξt) z : ℕ) = val z) :
    ∃ dsc, ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x)[descPos
        ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x) y.1 t]? = some dsc ∧
      (withStrips Lb sP valsS stripLab stripQ stripRead).valsProgram.run dsc = codes ξt ∧
      ∀ z, D z → ((withStrips Lb sP valsS stripLab stripQ stripRead).labR x dsc z : ℕ) = val z := by
  obtain ⟨h1, h2, h3⟩ := coreHead_places Lb sP valsS stripLab stripQ stripRead x c ρ₀ σ₀ hread codes hvals hy t ξt hm
  exact ⟨_, h1, h2, fun z hz => by rw [h3]; exact hlab z hz⟩

end HeadPlaces

section InLetter

variable {n : ℕ} {readers : Fin n → ℕ} {G H : Type}
  {mv : G → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (AL : Z → LiftSelAlg n readers G H mv) (σ : (z : Z) → (AL z).Sel) (s₀ : Σ a : Fin n, Fin (readers a))

open Classical in
/-- **The input letter of a core at a tuple**: the one letter of its input selection, `s₀` when it is not one
letter. -/
def coreInLetter (z : Z) : Σ a : Fin n, Fin (readers a) :=
  if h : ∃ s, (AL z).den (σ z) = [s] then h.choose else s₀

/-- An input selection of one letter is the input letter. -/
theorem den_coreInLetter (z : Z) (h : ∃ s, (AL z).den (σ z) = [s]) :
    (AL z).den (σ z) = [coreInLetter AL σ s₀ z] := by
  classical
  unfold coreInLetter
  split_ifs
  exact h.choose_spec

end InLetter

section TypedLetter

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The typed slot of a slot at a lift**: the slot of its letter typed at the lift. -/
def typedSlot (l : H) (x : Σ a : Fin n, Fin (readers a)) : Σ a : Fin R.letters, Fin (R.readerCount a) :=
  ⟨T.lo l x.1, finCongr (hreaders l x.1).symm x.2⟩

/-- The selected word of one slot at a lift is its typed slot. -/
theorem selWord_single (l : H) (x : Σ a : Fin n, Fin (readers a)) :
    T.selWord readers hreaders [x] l = [typedSlot T readers hreaders l x] := by
  rcases x with ⟨a, i⟩
  rfl

end TypedLetter

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram eraseDecorated finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)

section Head

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {St : Type} {eSt : BitEncoding St}
  {sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt)))}
  {readers : Fin R₀.letters → ℕ}
  {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N : ℕ} {Wk : CoreWalk RT R₀.signature H d mv (Fin N → Fin d)} {isLocal isStripP : CExpr R₀.signature → Bool}
  {c cl U : CExpr R₀.signature} {qJ vJ oJ : ℕ} {ρ₀ : H}

/-- **The frame at the root token of the closure of a core holds the offset of the core**, when the closure is read by
the probe evaluator (a local table or the start of a word subdivision). -/
theorem routeCore_closure_off [Inhabited St] (z : Fin N → Fin d) (enc : (Wk.AL z).Sel → St)
    (xI : WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St)) {sv : (Wk.AL z).Sel}
    (hsites : sitesP.run xI = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (frEnc enc)))
    (hb : (isLocal cl || isStripP (.comp cl U)) = true) :
    (probeOffPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run (xI, rootAt qJ cl) = oJ := by
  have hpos := tokens_length_pos cl
  have hle : qJ ≤ rootAt qJ cl := by
    simp only [rootAt]
    omega
  have hlt : rootAt qJ cl - qJ < (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z))
      (liftCompR 0) (Wk.AL z).take (Wk.AL z).drop Wk.ws isLocal isStripP cl qJ vJ oJ
      ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).length := by
    rw [length_probeSitesOfG]
    simp only [rootAt]
    omega
  rw [probeOffPG_run, probeFramePG_run, hsites, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_replicate]; exact hle), List.length_replicate,
    List.getElem?_map, probeSitesOfG_comp_walk _ _ _ _ _ _ _ hb, List.append_assoc,
    List.getElem?_append_left hlt, probeSitesOfG_root]
  rfl

variable [Inhabited St] {Context : Type} {bits : BitEncoding Context}
  {islLP : Program ((Context × List (Fin d)) × ℕ) (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))}
  {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {locLP stripLP leafLP : Program ℕ Bool NB BB} {localL stripL leafL : ℕ → Bool}
  {hr : ∀ a, RT.readerCount a ≤ d} {KT : ℕ}
  {unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a)} {Kmax Omax : ℕ}
  {tokP : Program St (List (Tok RT)) eSt (termBits RT)}
  {r : ℕ} {hr0 : 0 < r} {x : Context} {pc : ℕ} {z : Fin N → Fin d} {enc : (Wk.AL z).Sel → St}
  {eI : WEnvL Tb Gl R₀ H d} {fr₀ : WFrame (LiftSt H RT.Perms) St} {sv₀ : St} {sv : (Wk.AL z).Sel}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {P₀ : DecoProgram}
  {b : TDBase Tb Gl}

/-- **The label of the closure of a core at the route is the code of its value** (Lemmas 14.36 and 14.37): at the
root token of the closure, a table read by the probe evaluator, the turn tuple of the oracle at the closure at the
offset of the core, under the hypotheses of `routeKqIn` at the frames. -/
theorem routeKqCl (v : CoreVisit.Of Wk) {l : ℕ} {s₁ t₁ : ℕ × Bool} (hcl : cl = .table l s₁ t₁)
    (hpc : pc < c.tokens.length) (hisl : islLP.run ((x, List.ofFn z), pc) = (eI, (fr₀, sv₀)))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = eI)
    (hsites : sitesP.run (eI, (fr₀, sv₀)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (frEnc enc)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hb' : (isLocal cl || isStripP (.comp cl U)) = true)
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (A : SelAlg RT) (O : ℕ → A.Sel)
    (hden : ∀ o, denPrefix b.1.1.1 b.1.1.2.1 (otAt b.2.2.1 o) (List.range (KT + 1)) = (A.den (O o)).take (KT + 1))
    (k : Fin (Kmax + 1))
    (hk : ((v.row.y z).take (nVars cl) ++ oracleTurnsK hr A O KT cl oJ).length = k)
    (hcount : shapeCount readers d (CoreShape.closure k : CoreShape Kmax Omax) ≤ r)
    (inLP : Program (VisitIn RT (WEnvL Tb Gl R₀ H d × ℕ) St H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
      (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt H) (lettersBits readers)) :
    ((routeKq Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT readers unL Omax tokP bits islLP inLP code
        r hr0 1).run ((x, (pc, rootAt qJ cl, (.closure k : CoreShape Kmax Omax))), List.ofFn z) : ℕ) =
      valueCode readers d (CoreShape.closure k : CoreShape Kmax Omax)
        (coreClosureValue v cl (oracleTurnsK hr A O KT cl oJ) z) := by
  have htoks : eI.1.1.1 = c.tokens := by rw [← he, envLP_run]
  have hpc' : pc < eI.1.1.1.length := by rw [htoks]; exact hpc
  have hisl' : (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP).run ((x, List.ofFn z), pc) = ((eI, pc), (fr₀, sv₀)) := by
    rw [routeIslInProgram_run, hisl]
  have hscl : SubAt c 0 0 cl qJ vJ := SubAt.compL hJ
  have hkind : (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (eI, rootAt qJ cl) ≠
      coreNodeKindCode .local := by
    rw [routeKindP_kind he hlocL hstripL hleafL SubAt.refl cl qJ vJ hscl, hcl]
    simp only [coreKind]
    split_ifs <;> simp [coreNodeKindCode]
  have hτ : (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt qJ cl)) = oracleTurnsK hr A O KT cl oJ := by
    rw [routeTnAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc', ifProgram_run]
    split
    · next hc =>
        rw [isNatProgram_run] at hc
        exact absurd (of_decide_eq_true hc) hkind
    rw [routeTnProgram_run Tb LB Gl R₀ H d eSt sitesP hr KT _ he hscl rfl A O hden,
      routeCore_closure_off z enc _ hsites hb']
  have hnv : nVars cl = 0 := by rw [hcl]; rfl
  exact coreKq_cl_value (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d
    (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP) (upToRootProgram Tb LB Gl R₀ H d) readers d Omax
    (routeYsAt Tb LB Gl R₀ H d eSt sitesP) (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT)
    (routeTwAt Tb LB Gl R₀ H d eSt sitesP) inLP (routeSvAt Tb LB Gl R₀ H d eSt sitesP readers unL Omax tokP) code r
    hr0 x pc (rootAt qJ cl) (List.ofFn z) hisl' v cl _ z k hnv hτ hk hcount

end Head

end SymPlGH.Evaluation.Odd.Record.EvenProg
