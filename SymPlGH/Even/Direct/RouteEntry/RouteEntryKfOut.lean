module

public import SymPlGH.Even.Direct.TD.TDKfOutputs
public import SymPlGH.Even.Direct.Route.RouteRetypedInputs
public import SymPlGH.Even.Direct.Route.RouteKfEntries
public import SymPlGH.Even.Direct.Route.RouteFlowCores
public import SymPlGH.Even.Direct.Route.RouteQtTable
public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Even.Direct.Route.RouteIslandLabels

/-!
# The island-core entries other than the strips at the conditions of the walk

Lemma 14.37, at the lifts of the letters (Section 14).

Along the output of an island core the walk reaches a table entry other than a strip with the condition of the walk
at the node and the untyped letters of its input word. There the program of the island-core entries outputs the
output of the typed image of the entry on the retyped input (`kfOP_run_walk`):

* the program reads the typed reading only through its datum letters (`kfOP_lo_congr`);
* the node expands to an entry of the table, which is listed among the finitely many entries of the program, and the
  oracle value at its offset has one letter per reader slot of the entry, at most the bound of the program
  (`RouteIslandC.kfEntry_of_routeQt`: the walk condition `routeQt` at the node, a closure, local or leaf table of the
  island cores, `CoreTab`, other than a strip);
* the retyped input has the typed word of its untyped letters, the input word of the node, from the left lift of that
  word, and as many letters (`letters_rtR_typed`), at most the bound of the inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL NoDupRef SubAt listsUpTo mem_listsUpTo)

/-! ## The program at the conditions of the walk -/

section KfWalk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (hr : ∀ a, RT.readerCount a ≤ d)
  (KFE : List (ℕ × Word × Word)) (Kw KT KI : ℕ)

/-- **The program of the island-core entries reads the typed reading only through its datum letters.** -/
theorem kfOP_lo_congr {DT DT' : DecoReading RT} (h : DT.lo = DT'.lo) :
    kfOP Tb LB Gl d T readers hreaders un hun DT I lo₀ tl table₀ couponOut hr KFE Kw KT KI =
      kfOP Tb LB Gl d T readers hreaders un hun DT' I lo₀ tl table₀ couponOut hr KFE Kw KT KI := by
  unfold kfOP kfTabLP kfTabVal portDatum
  rw [h]

/-- **The program of the island-core entries at a listed entry with short ports** (`kfOP_run_letters` with the
bound `Kw` of the windows asked of the ports of the entry only): the windows of the environment read the typed words of
the nodes of the two ports, and the table reads the typed image of the entry. -/
theorem kfOP_run_hit {PT : DecoProgram} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} {ws : WordProgram}
    (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (lo₀ x)) (hd₀ : ∀ x, lo₀ (dualLetter x) = R₀.dual (lo₀ x))
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (Or : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature) (e : WEnvL Tb Gl R₀ H d) (hc : e.1.1.1 = c.tokens)
    (hwins : e.2.2.2.1 = windowsOf Kw (eraseDecorated PT))
    (hwords : ∀ j, (eraseDecorated PT).word j = (typedProgram T lo₀ tl ws).word j)
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    {l : ℕ} {a b : ℕ × Bool} {q v : ℕ} (hs : SubAt c 0 0 (.table l a b) q v)
    {e₀ : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)}
    (he₀ : table₀ l (portWordAt ws a) (portWordAt ws b) = some e₀)
    (hKFE : (l, portWordAt ws a, portWordAt ws b) ∈ KFE)
    (hwa : (portWordAt ws a).length ≤ Kw) (hwb : (portWordAt ws b).length ≤ Kw)
    (hdw : ∀ u₂ v₂ e₂, table₀ l u₂ v₂ = some e₂ → (portWordAt ws a).map lo₀ = u₂.map lo₀ →
      (portWordAt ws b).map lo₀ = v₂.map lo₀ → (⟨_, _, e₀⟩ : Σ a b, OExpr R₀.signature a b) = ⟨_, _, e₂⟩)
    (off : ℕ) (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens) (hOr : NoDupRef (Or off))
    (hTlen : (DecoSel.den PT DT (Or off)).length ≤ KT) (ρ t : H) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (hIlen : (DecoSel.den PT DT σ).length ≤ KI)
    (hLσ : SelWord.letters (DecoSel.den PT DT σ) =
      T.word ((SelWord.letters (DecoSel.den PT DT σ)).map un) (leftLift T.σ ((portWordAt ws a).map lo₀) ρ)) :
    (kfOP Tb LB Gl d T readers hreaders un hun DT I lo₀ tl table₀ couponOut hr KFE Kw KT KI).run
        (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
          encTyped T un e.2.1.2 σ)) =
      encTyped T un e.2.1.2 (kfOutT laws T I lo₀ table₀ PT DT couponOut l (portWordAt ws a) (portWordAt ws b) ρ
        (selTurns hr (DecoSel.den PT DT (Or off))) σ) := by
  have hkey := kfKeyLP_run_table Tb LB Gl d T readers un hun DT lo₀ tl hr Kw KT KI Or c e hc hwins hwords hmate hdual
    hctx hfits hsl hks hs hwa hwb off hturns hOr hTlen ρ t σ hσ hIlen
  have hmem : (l, (a.2, typedWordAt T lo₀ tl (ws.word a.1) 1), (b.2, typedWordAt T lo₀ tl (ws.word b.1) 1),
      selTurns hr (DecoSel.den PT DT (Or off)), ρ, untypeSel readers un hun (DecoSel.den PT DT σ)) ∈
      kfKeysT T readers lo₀ tl KFE KT KI := by
    simp only [kfKeysT, List.mem_flatMap, List.mem_map]
    refine ⟨(l, portWordAt ws a, portWordAt ws b), hKFE, a.2, by cases a.2 <;> simp, b.2, by cases b.2 <;> simp,
      selTurns hr (DecoSel.den PT DT (Or off)),
      mem_listsUpTo _ KT _ (by rw [length_selTurns]; exact hTlen) (fun x _ => List.mem_finRange x), ρ,
      Finset.mem_toList.mpr (Finset.mem_univ ρ), untypeSel readers un hun (DecoSel.den PT DT σ),
      mem_listsUpTo _ KI _ (by simp only [untypeSel, List.length_map]; exact hIlen)
        (fun x _ => Finset.mem_toList.mpr (Finset.mem_univ x)), ?_⟩
    rw [nodeWordOf_portWordAt, nodeWordOf_portWordAt]
  have hden : DecoSel.den PT DT σ = T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den PT DT σ))
      (leftLift T.σ ((portWordAt ws a).map lo₀) ρ) :=
    (selWord_untypeSel T readers hreaders un hun hunlo _ _ _ hLσ).symm
  rw [kfOP_run_eq, hkey, kfTabLP, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem,
    kfTabVal_eq readers hreaders KFE hKFE he₀ hdw _ _
      ((portDatum_typed hlo hunlo hd₀ a.2 (ws.word a.1) 1).trans (by rw [portWordAt_eq_ite]))
      ((portDatum_typed hlo hunlo hd₀ b.2 (ws.word b.1) 1).trans (by rw [portWordAt_eq_ite])),
    kfOutT_eq_hitOut T readers hreaders un I lo₀ couponOut PT DT hun l _ _ ρ _ σ hden]
  simp only [entryOf, he₀, Option.map_some, Option.bind_some]
  cases hitOut (laws := laws) T readers hreaders I couponOut ⟨_, _, e₀⟩ (selTurns hr (DecoSel.den PT DT (Or off))) ρ
      (untypeSel readers un hun (DecoSel.den PT DT σ)) with
  | none => rfl
  | some sw => rfl

variable (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (xl : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **The program of the island-core entries other than the strips at the conditions of the walk** (Lemma 14.37; the
hypothesis `hkfOT` of the data of an entry at a tuple): at every table node of the expression other than a strip,
under the condition `Qo` of the walk at the node and with the untyped letters of the input word of the node, `kfOP`
(at any reading `DT₀` with the datum letters of `DT`) outputs the annotated tokens of `kfOutT` on the input retyped
at the right lift (`rtR`).

The facts are those of `kfOP_run_hit`; `hQ` reads from `Qo` the entry of the node, listed in `KFE`, the bound
`KT` of the oracle value at its offset and the bound `Kw` of the windows at its port words
(`RouteIslandC.kfEntry_of_routeQt`); the retyped input is typed from the left
lift of the input word (`hrtL`, `letters_den_retypeRef`). -/
theorem kfOP_run_walk {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} {ws : WordProgram}
    (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)) (rail : Letter → Bool)
    (DT₀ : DecoReading RT) (hDT : DT₀.lo = DT.lo)
    (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (lo₀ x))
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hKI : Kw ≤ KI)
    (hact1 : ∀ g, act 1 g = g)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT xl P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (Or : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature) (e : WEnvL Tb Gl R₀ H d) (hc : e.1.1.1 = c.tokens)
    (hwins : e.2.2.2.1 = windowsOf Kw (eraseDecorated PT))
    (hwords : ∀ j, (eraseDecorated PT).word j = (typedProgram T lo₀ tl ws).word j)
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (hturns : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens) (hOr : ∀ off, NoDupRef (Or off))
    (hdw : ∀ l us vs us₂ vs₂ e₁ e₂, table₀ l us vs = some e₁ → table₀ l us₂ vs₂ = some e₂ →
      us.map lo₀ = us₂.map lo₀ → vs.map lo₀ = vs₂.map lo₀ →
        (⟨_, _, e₁⟩ : Σ a b, OExpr R₀.signature a b) = ⟨_, _, e₂⟩)
    (stripL : ℕ → Bool) (Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop) (ys : List (Fin d))
    (hQ : ∀ l a b y off ρ, Qo (.table l a b) y off ρ → stripL l = false →
      ∃ e₀, table₀ l (portWordAt ws a) (portWordAt ws b) = some e₀ ∧ (l, portWordAt ws a, portWordAt ws b) ∈ KFE ∧
        (DecoSel.den PT DT (Or off)).length ≤ KT ∧ (portWordAt ws a).length ≤ Kw ∧
          (portWordAt ws b).length ≤ Kw) :
    ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      Qo (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ →
      (∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws (.table l a b) = some (E, ps) →
          ((AL).den τ).map Sigma.fst = E.1) →
      stripL l = false →
      (kfOP Tb LB Gl d T readers hreaders un hun DT₀ I lo₀ tl table₀ couponOut hr KFE Kw KT KI).run
          (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 (rtR T readers hreaders un hun act PT DT hunlo hS hcons xl P ρ τ).1)) =
        encTyped T un e.2.1.2 (kfOutT laws T I lo₀ table₀ PT DT couponOut l (portWordAt ws a) (portWordAt ws b) ρ
          (selTurns hr (DecoSel.den PT DT (Or off))) (rtR T readers hreaders un hun act PT DT hunlo hS hcons xl P ρ
            τ).1) := by
  intro l a b q v hs off ρ t τ hq hlet hl
  obtain ⟨e₀, he₀, hK, hT, hwa, hwb⟩ := hQ l a b _ off ρ hq hl
  have hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws (.table l a b) =
      some (⟨_, _, e₀⟩, []) := by
    have he' : (datumExpansionAt lo₀ hd₀ rail table₀).table l (portWordAt ws a) (portWordAt ws b) = some e₀ := he₀
    simp only [CExpr.expandVars, he']
    rfl
  have hw : TSel.letters ((AL).den τ) = (portWordAt ws a).map lo₀ := hlet hE
  have hrt := letters_rtR_typed T readers hreaders un hun act PT DT hunlo hS hcons xl P hact1 hrtL ρ τ hw
  have hIlen : (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons xl P ρ τ).1).length ≤
      KI := by
    rw [hrt.2, List.length_map]
    exact le_trans hwa hKI
  rw [kfOP_lo_congr Tb LB Gl d T readers hreaders un hun I lo₀ tl table₀ couponOut hr KFE Kw KT KI hDT]
  exact kfOP_run_hit Tb LB Gl d T readers hreaders un hun I lo₀ tl table₀ couponOut hr KFE Kw KT KI DT hunlo hlo
    hd₀ hmate hdual Or c e hc hwins hwords hctx hfits hsl hks hs he₀ hK hwa hwb
    (fun u₂ v₂ e₂ h₂ hu hv => hdw _ _ _ _ _ _ _ he₀ h₂ hu hv) off (hturns off) (hOr off) hT ρ t _
    (rtR T readers hreaders un hun act PT DT hunlo hS hcons xl P ρ τ).2 hIlen hrt.1

end KfWalk

/-! ## The words of the leaf entries of the island cores -/

section LeafEntries

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K}

/-- **A leaf entry of the island cores reads its output word between two rail letters**: its input word has two
letters more than its output word. -/
theorem length_coreLeafEntries (lab : IslandShape → ℕ) (Zs : List Word) :
    ∀ y ∈ coreLeafEntries T lab Zs, y.2.1.length = y.2.2.length + 2 := by
  intro y hy
  simp only [coreLeafEntries, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨Z, -, s, -, rfl⟩ := hy
  simp

end LeafEntries

/-! ## The entry of a table node of the island cores of the route -/

section Entry

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table TR NT states)

/-- **The entry of a closure, local or leaf table of the island cores**, with a number at most the reader slots of
its entry (Lemma 14.37): a table node of the island cores (`CoreTab`) other than a strip, whose label has
an entry on the words of its ports, has a listed entry of the island data, and every number equal to the number of
its turn slots is at most the bound of the reader slots of the listed entries. -/
theorem kfEntry_of_coreTab {hd₀ : ∀ a, C.lo (dualLetter a) = (C.datum f conj).dual (C.lo a)} {railQ : Letter → Bool}
    {letterCup : ∀ a : Letter, OExpr (C.datum f conj).signature []
      [(datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table).letterOf a,
        (datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table).letterOf (dualLetter a)]}
    {ws : WordProgram} {trLabel l : ℕ} {a b : ℕ × Bool}
    (hcore : CoreTab D.closeL D.localL D.stripL D.leafL D.Zs ws trLabel
      (CExpr.table (S := (C.datum f conj).signature) l a b)) (hl : D.stripL l = false) {n : ℕ}
    (hqt : ∃ e₀, table l (portWordAt ws a) (portWordAt ws b) = some e₀ ∧
      n = (turnCoords (datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table) letterCup ws
        (.table l a b)).length) :
    ∃ e₀, table l (portWordAt ws a) (portWordAt ws b) = some e₀ ∧
      (l, portWordAt ws a, portWordAt ws b) ∈ D.locals ++ D.leafEntries ∧
      n ≤ (D.locals ++ D.leafEntries).foldr
        (fun y m => max m (((table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0 := by
  obtain ⟨e₀, he₀, hn⟩ := hqt
  have hmem : (l, portWordAt ws a, portWordAt ws b) ∈ D.locals ++ D.leafEntries := by
    refine D.mem_kfEntries ?_ he₀
    rcases hcore.2 with h | h
    · left
      simpa [hl] using h
    · exact Or.inr h
  have he' : (datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table).table l (portWordAt ws a)
      (portWordAt ws b) = some e₀ := he₀
  have htc : turnCoords (datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table) letterCup ws (.table l a b) =
      readSlots e₀ := by
    simp only [turnCoords, he']
    rfl
  refine ⟨e₀, he₀, hmem, ?_⟩
  rw [hn, htc]
  exact readSlots_le_kfTurnBound table _ hmem he₀

/-- **The ports of a closure, local or leaf table of the island cores are within the bound of the ports**
(Lemma 14.37): a closure or local entry is a local key of the route (`locKeysR_spec`, its kept entry being
its entry), and a leaf entry on a word of the leaves reads that word between two rail letters (`hleafIn`), within the
bound `K` (`K_leaf`). -/
theorem kfPorts_le_keyK (railK : Letter → Bool)
    (hleafIn : ∀ y ∈ D.leafEntries, y.2.1.length = y.2.2.length + 2) {ws : WordProgram} {trLabel l : ℕ}
    {a b : ℕ × Bool} (hcore : CoreTab D.closeL D.localL D.stripL D.leafL D.Zs ws trLabel
      (CExpr.table (S := (C.datum f conj).signature) l a b)) (hl : D.stripL l = false)
    {e₀ : OExpr (C.datum f conj).signature ((portWordAt ws a).map C.lo) ((portWordAt ws b).map C.lo)}
    (he₀ : table l (portWordAt ws a) (portWordAt ws b) = some e₀) :
    (portWordAt ws a).length ≤ D.keyK railK ∧ (portWordAt ws b).length ≤ D.keyK railK := by
  have hKk : D.K ≤ D.keyK railK := le_max_left _ _
  rcases hcore.2 with h | ⟨hlf, hZ⟩
  · have hcl : (D.closeL l || D.localL l) = true := by simpa [hl] using h
    have hnl : D.leafL l = false := by
      cases hlf : D.leafL l
      · rfl
      · have := (D.leaf_disj l hlf).1
        rw [hcl] at this
        exact absurd this (by simp)
    have hk : (C.routeExpansion f conj railK D.keptTable).table l (portWordAt ws a) (portWordAt ws b) = some e₀ := by
      show D.keptTable l _ _ = some e₀
      unfold keptTable
      split_ifs with h'
      · exact he₀
      · exact absurd (fun h'' => by rw [hnl] at h''; cases h'') h'
    obtain ⟨hmem', hbd, -⟩ := D.locKeysR_spec railK
    have hb := hbd _ (hmem' l hcl _ _ e₀ hk)
    exact ⟨hb.1.trans (D.locWR_le_keyK railK), hb.2.trans (D.locWR_le_keyK railK)⟩
  · have h2 : (portWordAt ws a).length = (portWordAt ws b).length + 2 :=
      hleafIn _ (D.leafEntries_mem l _ _ e₀ hlf he₀ hZ)
    have hK := D.K_leaf _ hZ
    exact ⟨by omega, by omega⟩

/-- **The entry of a table node of the island cores under the condition of the walk** (Lemmas 14.36 and 14.37):
under `routeQt` at a closure, local or leaf table node of the island cores other than a strip, the node has a listed
entry, the oracle value at its offset at most as many letters as the bound of the reader slots of the listed
entries, and its ports are within the bound of the ports (`routeQt_table`, `kfEntry_of_coreTab`, `kfPorts_le_keyK`). -/
theorem kfEntry_of_routeQt {lawsQ : (TD.datum f conj).Laws} {H : Type} [Group H] [Fintype H]
    {T : LiftedLetters (TD.datum f conj) (C.datum f conj).letters H} {readers : Fin (C.datum f conj).letters → ℕ}
    {act : H → (TD.datum f conj).Perms → (TD.datum f conj).Perms} {PT : DecoProgram}
    {DT : DecoReading (TD.datum f conj)}
    {mat : ∀ k, Matrix (WordIdx T.dim ((C.datum f conj).signature.output k))
      (WordIdx T.dim ((C.datum f conj).signature.input k)) L.K}
    {hd₀ : ∀ a, C.lo (dualLetter a) = (C.datum f conj).dual (C.lo a)} {railQ : Letter → Bool} {ws : WordProgram}
    {trLabel : ℕ} {d : ℕ} {hr : ∀ a, (TD.datum f conj).readerCount a ≤ d} {code : (TD.datum f conj).Perms ↪ Fin d}
    {A : H → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} {lo' : Letter → Fin (TD.datum f conj).letters}
    {tl : Letter → H → Letter} {hrL : ∀ a, readers a ≤ d}
    {letterCup : ∀ a : Letter, OExpr (C.datum f conj).signature []
      [(datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table).letterOf a,
        (datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table).letterOf (dualLetter a)]}
    {Or Ir : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms} {l : ℕ} {a b : ℕ × Bool} {y : List (Fin d)}
    {off : ℕ} {ρ : H}
    (hq : routeQt T readers act PT DT C.lo hd₀ railQ table ws trLabel hr code A lo' tl hrL
      (turnCoords (datumExpansionAt (R := C.datum f conj) C.lo hd₀ railQ table) letterCup ws) (laws := lawsQ)
      (mat := mat) Or Ir
      (.table l a b) y off ρ)
    (hcore : CoreTab D.closeL D.localL D.stripL D.leafL D.Zs ws trLabel
      (CExpr.table (S := (C.datum f conj).signature) l a b)) (hl : D.stripL l = false) (railK : Letter → Bool)
    (hleafIn : ∀ y ∈ D.leafEntries, y.2.1.length = y.2.2.length + 2) :
    ∃ e₀, table l (portWordAt ws a) (portWordAt ws b) = some e₀ ∧
      (l, portWordAt ws a, portWordAt ws b) ∈ D.locals ++ D.leafEntries ∧
      (DecoSel.den PT DT (Or off)).length ≤ (D.locals ++ D.leafEntries).foldr
        (fun y m => max m (((table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0 ∧
      (portWordAt ws a).length ≤ D.keyK railK ∧ (portWordAt ws b).length ≤ D.keyK railK := by
  obtain ⟨e₀, he₀, hm, hT⟩ := D.kfEntry_of_coreTab hcore hl (routeQt_table T readers act PT DT C.lo hd₀ railQ table ws
    trLabel hr code A lo' tl hrL _ Or Ir hq)
  exact ⟨e₀, he₀, hm, hT, D.kfPorts_le_keyK railK hleafIn hcore hl he₀⟩

end RouteIslandC

end Entry

end SymPlGH.Record.Direct
