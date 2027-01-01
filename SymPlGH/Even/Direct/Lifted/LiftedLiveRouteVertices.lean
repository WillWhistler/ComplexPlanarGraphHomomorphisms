module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveVertices
public import SymPlGH.Even.Direct.Lifted.LiftedLiveRouteInstance
public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompat
public import SymPlGH.Even.Direct.Elim.ElimCoupon

/-!
# The live vertices of a decorated replay at the typed datum

Lemma 14.34, read at the typed datum (Lemmas 14.34 and 14.37). At a
decorated replay, with the node data of its live vertices (`decoNodePorts`, `decoNodeTurns`, `decoNodeCarried`,
`decoTypingNodeMarks`, the reset runs `decoRd`), read at the typed datum (the member reading `rdTD`, the admissible
values `AdmTD` shifted by a base, the variables read by `VarReadTD`, the positions carried by `SlotAtTD`), a coupon
vertex is live at every right lift at which it is in order (`liveOK_couponTD`).

The facts of the typed datum close the clauses of the readings: the reader variables read slots of their letters and
the occurrence variables the code of the label of their leaf (`readsRange_of_varReadsL`, `varReadsL_occ`), a carried
position depends only on the slot of its variable (`varCarriedL_congr`), moving one frame by a label keeps the twists
of the frames (`admTDShift_update`), the decorated word of the row has the reader counts of the row word
(`readerCounts_rowDenL`), an oracle reading exists when every carried variable has a slot carrying its positions
(`exists_oracleReadingL`), and a reading reading the starts reads at the start variables the values of an oracle
reading carrying the starts (`startVals_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation}

/-! ## The readings at the typed datum -/

section Readings

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {d : ℕ} (code : RT.Perms ↪ Fin d)

/-- A reader variable read at the typed datum reads a slot of its letter. -/
theorem varReadTD_some (l : H) (a : Fin R₀.letters) (m : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (v : Fin d)
    (h : VarReadTD hτ code l (some a) m v) : v.val < R₀.readerCount a := h

/-- An occurrence variable read at the typed datum reads the code of the label of its leaf. -/
theorem varReadTD_none (l : H) (m : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (v v' : Fin d)
    (h : VarReadTD hτ code l none m v) (h' : VarReadTD hτ code l none m v') : v = v' :=
  (h : v = code m.left).trans (h' : v' = code m.left).symm

variable (outP : CExpr R₀.signature → H)

/-- **Moving one frame by a label keeps the admissible values of the typed datum**: the leaves are kept and the twist
of every frame is kept (`right_update_inl`). -/
theorem admTD_update (ν : ℕ → H) (ρ : H) (c : CExpr R₀.signature)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (J : ℕ) (g : RT.Perms) (h : AdmTD hτ outP ν ρ c leaf fr) :
    AdmTD hτ outP ν ρ c leaf (Function.update fr J (SemidirectProduct.inl g * fr J)) :=
  ⟨h.1, fun f => (right_update_inl _ fr J g f).trans (h.2 f)⟩

end Readings

/-! ## Admissible values at one lift -/

section AdmMono

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  {Adm Adm' : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (ent : ℕ × Bool → List Bool) (rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}

/-- A state in order at the lifts stays so for fewer admissible values at its lift. -/
theorem elimStateOKL_adm_mono (h : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC
      tabF P mr Adm wv pl segs addr Rd Cr ρ row x) (hm : ∀ c leaf fr, Adm' ρ c leaf fr → Adm ρ c leaf fr) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm' wv pl segs addr
      Rd Cr ρ row x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun leaf fr hA => h.2.2.2.2.1 leaf fr (hm _ _ _ hA),
    fun leaf fr y hA => h.2.2.2.2.2 leaf fr y (hm _ _ _ hA)⟩

/-- A state in order off the pairs stays so for fewer admissible values at its lift. -/
theorem elimStateOKFL_adm_mono {free : List ℕ} {ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)}
    (h : ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free ER row x) (hm : ∀ c leaf fr, Adm' ρ c leaf fr → Adm ρ c leaf fr) :
    ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm' wv pl segs addr
      Rd Cr ρ free ER row x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun leaf fr hA => h.2.2.2.2.1 leaf fr (hm _ _ _ hA),
    fun leaf fr y hA => h.2.2.2.2.2 leaf fr y (hm _ _ _ hA)⟩

/-- A live state stays live for fewer admissible values at its lift. -/
theorem liveStateOKL_adm_mono {mk : StartMarks}
    (h : LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr
      ent rd rr Rd Cr ρ row x mk) (hm : ∀ c leaf fr, Adm' ρ c leaf fr → Adm ρ c leaf fr) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm' pl segs addr ent
      rd rr Rd Cr ρ row x mk :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun leaf fr y t hA => h.2.2.2.2 leaf fr y t (hm _ _ _ hA)⟩

end AdmMono

/-! ## The slots of the carried variables at the typed datum -/

section SlotsTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (hr : ∀ a, RT.readerCount a ≤ d) (outP : CExpr R₀.signature → H)

include hcount hr in
/-- **The carried variables of a node hold slots carrying their positions at the typed datum** (Lemmas 14.34 and 14.37):
at every lift, when every carried entry reads at its variable the untyped letter of its decorated letter, its port is
typed by some twist, and no two entries share a variable. The slot is that of the letter
read at its carried lift `tdCl` (`globalSlot_tdKey`), whatever the lift of the variable. -/
theorem slotsAtTD_of_entries [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (c : CExpr R₀.signature)
    (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (ρ : H) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hk : ∀ e ∈ E, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      (CExpr.varKinds c)[e.2.2]? = some (some (lo t'.1)) ∧
      ∃ u, TypesPort T lo st (fun h => (pv h).right) P (e.2.1.1, e.2.1.2.2) u)
    (huniq : ∀ e ∈ E, ∀ e' ∈ E, e'.2.2 = e.2.2 → e' = e) :
    ∀ e ∈ E, ∃ w : Fin d, ∀ k' l', (CExpr.varKinds c)[e.2.2]? = some k' → (varLiftsL outP ρ c)[e.2.2]? = some l' →
      VarReadTD hτ code l' k' (leaf e.2.2) w ∧ ∀ e' ∈ E, e'.2.2 = e.2.2 →
        SlotAtTD T lo hτ pv D₀ P st d l' k' w.val e'.2.1 (e'.1.eval leaf fr) := by
  intro e he
  obtain ⟨t', ht', hkind, hty⟩ := hk e he
  obtain ⟨w, -, hw, hS⟩ := slotAtTD_of_typed T lo tl loT hτ pv D₀ untyped hcount P κ st hr I (g := e.1.eval leaf fr)
    (l := tdCl T lo tl loT hτ pv D₀ untyped hcount P κ e.2.1 (e.1.eval leaf fr)) ht' hty rfl
  refine ⟨w, fun k' l' hk' _ => ?_⟩
  rw [hkind] at hk'
  obtain rfl := Option.some.inj hk'
  refine ⟨hw, fun e' he' hee => ?_⟩
  rw [huniq e he e' he' hee]
  exact hS

omit [Fintype H] in
/-- **The typing starts at the carried variables read the starts of their labels** (Lemma 14.34): at a
reading carrying the carried entries at the typed datum, a typing start at the variable of an entry whose decorated
letter has its label and the kind of its letter, its member times its decorations the unit, reads the start of the label
of that letter. -/
theorem startsAtTD_of_entries [RT.PrincipalReaders]
    (c : CExpr R₀.signature) (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (ρ : H)
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (mk : StartMarks) (Ds : DecoReading R₀)
    (hDs : ∀ lab a, (Ds.start lab a : ℕ) = D₀.start lab a)
    (hst : ∀ s ∈ mk.1, ∀ e ∈ E, e.2.2 = s.2 → ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      (CExpr.varKinds c)[e.2.2]? = some (some (lo t'.1)) ∧ t'.2.1 = s.1 ∧
        ev e.1 * decoPairU hτ.act hτ.mul pv t' = 1)
    (y₀ : List (Fin d)) (hC : ∀ e ∈ E, VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) ρ c y₀ e.2.1 e.2.2 (ev e.1)) :
    ∀ s ∈ mk.1, s.2 ∈ E.map (fun e => e.2.2) →
      ∃ a, (CExpr.varKinds c)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ) := by
  intro s hs hmem
  obtain ⟨e, he, hes⟩ := List.mem_map.mp hmem
  obtain ⟨t', ht', hkind, hlab, hone⟩ := hst s hs e he hes
  obtain ⟨k, l, -, -, hS⟩ := hC e he
  refine ⟨lo t'.1, hes ▸ hkind, ?_⟩
  rw [← hes, slotAtTD_start T lo hτ pv D₀ P st d hS t' ht' hone, hDs, hlab]


end SlotsTD

/-! ## The carried positions of an owner -/

section Carried

variable {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (TR : ReplayTable K) (Dd : ReplayDeco)

/-- **The carried positions of the reads of a node of a decorated replay**: those of the reads of its strand starts
over the members of its runs. -/
def decoReadsCarried (p : MacroState) (v : MacroVertex) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  readsCarried (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.words p)
    (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p) v.2
    (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (decoRd NT Dd) p v)
    (startPieces Dd.progOf Dd.addrOf p)
    (nodeExprC NT TR p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
      (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) v)

/-- **The carried positions of an owner of a decorated replay** are those of its recipe, then those of its reads. -/
theorem decoNodeCarried_owner (p : MacroState) (v : MacroVertex) (recipe : SymPlGH.Record.Direct.Expr)
    (hrec : v.1 = .inr recipe) :
    decoNodeCarried X NT TR Dd p v = passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (Dd.prog p) recipe 0 0 [] ++
      decoReadsCarried X NT TR Dd p v := by
  simp only [decoNodeCarried, nodeCarriedOf, decoReadsCarried, hrec]

end Carried

/-! ## A coupon vertex at the typed datum -/

section Coupon

variable {K : Type} [Field K] [StarRing K] {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (TR : ReplayTable K) (Dd : ReplayDeco)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
  (rail : Letter → Bool)
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr R₀.signature → H)
  (wp : CExpr R₀.signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (Ds : DecoReading R₀) (ν : ℕ → H) (pl : H → ℕ × Bool → H)

set_option quotPrecheck false in
local notation "𝓡" p:max => rdTD T lo tl loT hτ pv D₀ untyped hcount (Dd.prog p) κ
set_option quotPrecheck false in
local notation "𝓦" p:max => tdWordReader T lo tl loT hτ pv D₀ untyped hcount (Dd.prog p) κ X (Dd.words p) wp outP
set_option quotPrecheck false in
local notation "𝒜" => AdmTD hτ outP ν
set_option quotPrecheck false in
local notation "𝒱" => VarReadsL outP (VarReadTD hτ code)
set_option quotPrecheck false in
local notation "𝒞" p:max => VarCarriedL outP (SlotAtTD T lo hτ pv D₀ (Dd.prog p) st d)
set_option quotPrecheck false in
local notation "𝒩" p:max v:max => nodeW X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
  (decoNodeTurns NT Dd tabVOf rail) (decoNodeCarried X NT TR Dd) p v
set_option quotPrecheck false in
local notation "𝔐" p:max v:max => decoTypingNodeMarks NT TR Dd p v

/-- **A coupon vertex of a decorated replay is live at the typed datum** (Lemma 14.34):
a vertex whose label is not of list `1`, an occurrence of empty input on the word of its row of distinct ports, in
order at a right lift `ρ` at the admissible values of the typed datum shifted by the base `b`, with the typing starts as
its marks, ranked, every carried variable holding a slot of its letter carrying its positions at `ρ`, the typing starts
at the carried variables read at the starts of their labels at `ρ`, its carried variables past the occurrence variable,
the reader variables of its leaving letters and of its read runs typing starts, reads no input and is live at `ρ`: the
readings at other lifts do not enter (`liveStateOKL_adm_mono`). -/
theorem liveOK_couponTD (p : MacroState)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hletters : RunLettersL T X (Dd.words p) (Dd.prog p) (𝓡 p) outP pl (Dd.segsOf p) (Dd.addrOf p))
    (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l) (hL1 : NT.listOne l = false) (k : Fin R₀.signature.coupons)
    (hk : NT.occNode l (rowWord (Dd.words p) (Dd.addrOf p) v.2) = some k) (hin : R₀.signature.input k = [])
    (hout : R₀.signature.output k = (rowWord (Dd.words p) (Dd.addrOf p) v.2).map X.letterOf)
    (hnd : v.2.Nodup) (he0 : portWordAt (Dd.words p) ((Dd.progOf p).length, false) = [])
    (hpieces : ∀ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st ∈ v.2 →
      ReadCut X (Dd.words p) (Dd.addrOf p) (fun q => X.letterOf ((portWordAt (Dd.words p) q).headD (0, false)))
        (readEnd (Dd.prog p)) st)
    (b : ℕ) (ρ : H)
    (hE : ElimStateOKL T hreaders code hr act inProgram outP X (Dd.words p) letterCup couponOutL carries tabC tabF
      (Dd.prog p) (𝓡 p) (AdmShift (𝓡 p) 𝒜 b) (𝓦 p) pl (Dd.segsOf p) (Dd.addrOf p) 𝒱 (𝒞 p) ρ v.2 (𝒩 p v))
    (hmk : MarksOK X (Dd.words p) letterCup (𝒩 p v).1 (𝔐 p v))
    (hrank : NodeRankAbsR (Dd.entOf p) (Dd.rrOf p) (Dd.segsOf p) (decoRd NT Dd p) v.2 (𝒩 p v).2.1)
    (hsl : ∀ leaf fr, AdmShift (𝓡 p) 𝒜 b ρ (𝒩 p v).1 leaf fr → ∀ e ∈ (𝒩 p v).2.2.2, ∃ w : Fin d,
      ∀ k' l', (CExpr.varKinds (𝒩 p v).1)[e.2.2]? = some k' → (varLiftsL outP ρ (𝒩 p v).1)[e.2.2]? = some l' →
        VarReadTD hτ code l' k' (leaf e.2.2) w ∧ ∀ e' ∈ (𝒩 p v).2.2.2, e'.2.2 = e.2.2 →
          SlotAtTD T lo hτ pv D₀ (Dd.prog p) st d l' k' w.val e'.2.1 (e'.1.eval leaf fr))
    (hstartC : ∀ leaf fr (y₀ : List (Fin d)), AdmShift (𝓡 p) 𝒜 b ρ (𝒩 p v).1 leaf fr →
      (∀ e ∈ (𝒩 p v).2.2.2, (𝒞 p) ρ (𝒩 p v).1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ s ∈ (𝔐 p v).1, s.2 ∈ (𝒩 p v).2.2.2.map (fun e => e.2.2) →
        ∃ a, (CExpr.varKinds (𝒩 p v).1)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ))
    (hcar : ∀ e ∈ (𝒩 p v).2.2.2, 1 ≤ e.2.2)
    (hcm : ∀ m ∈ couponMarks (Dd.prog p) 1 (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))),
      m.2 ∈ (𝔐 p v).1.map Prod.snd)
    (hW : ∀ q, portLenW (Dd.prog p) (Dd.segsOf p) q = (portWordAt (Dd.words p) (portAt (Dd.addrOf p) q)).length)
    (hrd : ∀ q ∈ v.2, ∀ i < (Dd.segsOf p q.1).length, (Dd.entOf p q).getD i false = true →
      (decoRd NT Dd p q).getD i false = true →
      ∃ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st = q ∧
        (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length =
          (((portSegsW (Dd.segsOf p) q).take i).map fun s => (Dd.prog p).len s.1).sum ∧
        (Dd.prog p).len ((portSegsW (Dd.segsOf p) q).getD i (0, false)).1 = 1 ∧
        ∀ w, ((((Dd.prog p).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, w) ∈
          readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2 (nVars (occExpr (S := R₀.signature) k))
            (startPieces Dd.progOf Dd.addrOf p) → w ∈ (𝔐 p v).1.map Prod.snd) :
    inLen (Dd.words p) (nodeExprReadsC X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v) = 0 ∧
      LiveStateOKL T hreaders code act inProgram outP X (Dd.words p) letterCup couponOutL carries tabC tabF (Dd.prog p) Ds
        (𝓡 p) (AdmShift (𝓡 p) 𝒜 b) pl (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (decoRd NT Dd p) (Dd.rrOf p) 𝒱 (𝒞 p)
        ρ v.2 (𝒩 p v) (𝔐 p v) := by
  have hx : (𝒩 p v).1 = withReads (fun q => X.letterOf ((portWordAt (Dd.words p) q).headD (0, false)))
      (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p) v.2 (startPieces Dd.progOf Dd.addrOf p)
      (occExpr k) :=
    nodeExprReadsC_coupon X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v l k hl hL1 hk
  refine ⟨by
    show inLen (Dd.words p) (𝒩 p v).1 = 0
    rw [hx, inLen_withReads, inLen_occExpr _ k hin], ?_⟩
  have hO : outLettersC X (Dd.words p) (𝒩 p v).1 = (rowWord (Dd.words p) (Dd.addrOf p) v.2).map X.letterOf := by
    rw [hx]
    exact outLettersC_withReads X (Dd.words p) (Dd.progOf p).length (Dd.addrOf p) _ (readEnd (Dd.prog p)) v.2 he0 _
      _ hpieces (by rw [outLettersC_occExpr, hout])
  have hRR : ∀ (ρ' : H) leaf (y : List (Fin d)), 𝒱 ρ' leaf (𝒩 p v).1 y → ReadsRange (𝒩 p v).1 y :=
    fun ρ' leaf y h => readsRange_of_varReadsL outP (varReadTD_some hτ code) h
  refine liveStateOKL_adm_mono T hreaders code act inProgram outP X (Dd.words p) letterCup couponOutL carries tabC tabF
    (Dd.prog p) Ds (𝓡 p) pl (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (decoRd NT Dd p) (Dd.rrOf p) 𝒱 (𝒞 p)
    (Adm := fun ρ' c leaf fr => ρ' = ρ ∧ AdmShift (𝓡 p) 𝒜 b ρ' c leaf fr) ?_ fun _ _ _ h => ⟨rfl, h⟩
  refine liveOK_couponL T hreaders code hr act inProgram outP X (Dd.words p) letterCup couponOutL carries tabC tabF
    (Dd.prog p) Ds (𝓡 p) (fun ρ' c leaf fr => ρ' = ρ ∧ AdmShift (𝓡 p) 𝒜 b ρ' c leaf fr) (𝓦 p) pl (Dd.segsAt p)
    (Dd.addrOf p) (Dd.entOf p) (decoRd NT Dd p)
    (Dd.rrOf p) 𝒱 (𝒞 p) couponLettersL _ _ _ v.2 hnd he0 _ k hin hout hpieces (Dd.entOf_eq p) (𝒩 p v) (𝔐 p v) hx
    (elimStateOKL_adm_mono T hreaders code hr act inProgram outP X (Dd.words p) letterCup couponOutL carries tabC tabF
      (Dd.prog p) (𝓡 p) (𝓦 p) pl (Dd.segsOf p) (Dd.addrOf p) 𝒱 (𝒞 p) hE fun _ _ _ h => h.2)
    hmk hrank hRR
    (fun ρ' leaf y y' h h' => varReadsL_occ outP (varReadTD_none hτ code) h h')
    (fun ρ' leaf fr y hA hR => by
      obtain ⟨rfl, hA⟩ := hA
      exact exists_oracleReadingL outP (𝒩 p v).2.2.2 (AccTerm.eval leaf fr) hE.2.2.1 (hsl leaf fr hA) hR)
    (fun ρ' y y' j i g hs h => varCarriedL_congr outP hs h)
    (fun ρ' leaf fr J g hA => ⟨hA.1, admShift_update (𝓡 p) 𝒜 (fun ρ'' c leaf' fr' J' g' h =>
      admTD_update hτ outP ν ρ'' c leaf' fr' J' g' h) b ρ' _ leaf fr J g hA.2⟩)
    (fun ρ' leaf fr _ => (readerCounts_rowDenL T hreaders X (Dd.words p) (Dd.prog p) (𝓡 p) outP pl
      (fun e => segPairs (Dd.segsAt p (Dd.addrOf p e))) (Dd.addrOf p) hletters ρ' _ v.2 (𝒩 p v).2.1 hE.1).trans
      (by rw [hO]))
    ((𝔐 p v).1.map Prod.snd)
    (fun ρ' leaf fr y t y₀ hA hR hS hR₀ hC hkeep => by
      obtain ⟨rfl, hA⟩ := hA
      exact startVals_agree X (Dd.words p) letterCup Ds (𝒩 p v).1 (𝔐 p v)
        ((𝒩 p v).2.2.2.map fun e => e.2.2) y t y₀ hS (hRR _ leaf y hR)
        (fun i hi => hkeep i fun e he hei => hi (List.mem_map.mpr ⟨e, he, hei⟩))
        (hstartC leaf fr y₀ hA hC))
    hcar hcm hW hrd

end Coupon

section Owner

variable {K : Type} [Field K] [StarRing K] {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (TR : ReplayTable K) (Dd : ReplayDeco)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
  (rail : Letter → Bool)
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr R₀.signature → H)
  (wp : CExpr R₀.signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (Ds : DecoReading R₀) (ν : ℕ → H) (pl : H → ℕ × Bool → H)

set_option quotPrecheck false in
local notation "𝓡" p:max => rdTD T lo tl loT hτ pv D₀ untyped hcount (Dd.prog p) κ
set_option quotPrecheck false in
local notation "𝓦" p:max => tdWordReader T lo tl loT hτ pv D₀ untyped hcount (Dd.prog p) κ X (Dd.words p) wp outP
set_option quotPrecheck false in
local notation "𝒜" => AdmTD hτ outP ν
set_option quotPrecheck false in
local notation "𝒱" => VarReadsL outP (VarReadTD hτ code)
set_option quotPrecheck false in
local notation "𝒞" p:max => VarCarriedL outP (SlotAtTD T lo hτ pv D₀ (Dd.prog p) st d)
set_option quotPrecheck false in
local notation "𝒩" p:max v:max => nodeW X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
  (decoNodeTurns NT Dd tabVOf rail) (decoNodeCarried X NT TR Dd) p v
set_option quotPrecheck false in
local notation "𝔐" p:max v:max => decoTypingNodeMarks NT TR Dd p v
set_option quotPrecheck false in
local notation "𝒲" p:max => Dd.words p
set_option quotPrecheck false in
local notation "ℭ" p:max r:max => recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r
set_option quotPrecheck false in
local notation "𝒫" p:max v:max r:max => passCuts NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
  (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
  (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) X letterCup r 0 0 0 []
set_option quotPrecheck false in
local notation "𝒫ℛ" p:max v:max r:max => passCarriedR NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
  (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
  (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (Dd.prog p) r 0 0 []
set_option quotPrecheck false in
local notation "𝒫𝒞" p:max v:max r:max => passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
  (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
  (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (Dd.prog p) r 0 0 []

/-- **An owner vertex of a decorated replay is live at the typed datum** (Lemma 14.34): an owner whose carried positions
are those of its recipe and those `RD` of its reads, in order at a right lift `ρ` off the return slots of its cuts at
the carried positions of its recipe but the returns and those of its reads (`ElimStateOKFL`), at the admissible values
of the typed datum shifted by the base `b`, with the typing starts as its marks, every carried variable but the returns
holding a slot of its letter carrying its positions at `ρ`, the typing starts at the carried variables read at the
starts of their labels at `ρ`, with the facts of its recipe, its strands and its read runs of `liveOK_ownerVertexL` (the
returns at `ρ`), reads no input and is live at `ρ`. -/
theorem liveOK_ownerTD (p : MacroState) (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hletters : RunLettersL T X (𝒲 p) (Dd.prog p) (𝓡 p) outP pl (Dd.segsOf p) (Dd.addrOf p))
    (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hcutRail : ∀ w, Dd.cutsAt p w ≠ [] → railWord rail (portWordAt (𝒲 p) (Dd.raOf p w, false)) = false)
    (v : MacroVertex) (recipe : Recipe) (hrec : v.1 = .inr recipe) (RD : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (hx3 : (𝒩 p v).2.2.2 = (𝒫𝒞 p v recipe) ++ RD)
    (hnd : v.2.Nodup) (he0 : portWordAt (𝒲 p) ((Dd.progOf p).length, false) = [])
    (hpieces : ∀ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st ∈ v.2 →
      ReadCut X (𝒲 p) (Dd.addrOf p) (fun q => X.letterOf ((portWordAt (𝒲 p) q).headD (0, false)))
        (readEnd (Dd.prog p)) st)
    (hout : outLettersC X (𝒲 p) (ℭ p recipe) = (rowWord (𝒲 p) (Dd.addrOf p) v.2).map X.letterOf)
    (b : ℕ) (ρ : H)
    (hE : ElimStateOKFL T hreaders code hr act inProgram outP X (𝒲 p) letterCup couponOutL carries tabC tabF (Dd.prog p)
      (𝓡 p) (AdmShift (𝓡 p) 𝒜 b) (𝓦 p) pl (Dd.segsOf p) (Dd.addrOf p) 𝒱 (𝒞 p) ρ ((𝒫 p v recipe).map Prod.snd)
      ((𝒫ℛ p v recipe) ++ RD) v.2 (𝒩 p v))
    (hcr : RecipeCapsRead (𝒲 p) (Dd.raOf p) rail X letterCup recipe)
    (hW : WordsOK NT (𝒲 p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p) X carries recipe)
    (hin : inLen (𝒲 p) (ℭ p recipe) = 0) (hmk : MarksOK X (𝒲 p) letterCup (𝒩 p v).1 (𝔐 p v))
    (htyp : LetTyped X (𝒲 p) (ℭ p recipe))
    (htabs : LiftedLetters.TablesOKL X (𝒲 p) letterCup tabC tabF tabOrig tabSteps (ℭ p recipe))
    (hrank : NodeRankAbsR (Dd.entOf p) (Dd.rrOf p) (Dd.segsOf p) (decoRd NT Dd p) v.2 (𝒩 p v).2.1)
    (hsl : ∀ leaf fr, AdmShift (𝓡 p) 𝒜 b ρ (𝒩 p v).1 leaf fr → ∀ e ∈ (𝒫ℛ p v recipe) ++ RD,
      ∃ w : Fin d, ∀ k' l', (CExpr.varKinds (𝒩 p v).1)[e.2.2]? = some k' →
        (varLiftsL outP ρ (𝒩 p v).1)[e.2.2]? = some l' → VarReadTD hτ code l' k' (leaf e.2.2) w ∧
          ∀ e' ∈ (𝒫ℛ p v recipe) ++ RD, e'.2.2 = e.2.2 →
            SlotAtTD T lo hτ pv D₀ (Dd.prog p) st d l' k' w.val e'.2.1 (e'.1.eval leaf fr))
    (hstartC : ∀ leaf fr (y₀ : List (Fin d)), AdmShift (𝓡 p) 𝒜 b ρ (𝒩 p v).1 leaf fr →
      (∀ e ∈ (𝒫ℛ p v recipe) ++ RD, (𝒞 p) ρ (𝒩 p v).1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ s ∈ (𝔐 p v).1, s.2 ∈ ((𝒫ℛ p v recipe) ++ RD).map (fun e => e.2.2) →
        ∃ a, (CExpr.varKinds (𝒩 p v).1)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ))
    (hconn : ConnAnchoredF X (𝒲 p) letterCup carries tabOrig tabSteps ((𝒫 p v recipe).map Prod.snd)
      (ℭ p recipe) (rowTags (Dd.prog p) (Dd.segsOf p) (Dd.entOf p) (Dd.rrOf p) v.2) ((𝔐 p v).1.map Prod.snd))
    (hvars : ∀ e ∈ (𝒩 p v).2.2.2, e.2.2 < nVars (ℭ p recipe) →
      ∃ a, ((∃ m, m < (rowTags (Dd.prog p) (Dd.segsOf p) (Dd.entOf p) (Dd.rrOf p) v.2).length ∧ a = .inr m) ∨
        ∃ w ∈ (𝔐 p v).1.map Prod.snd, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLinkF X (𝒲 p) letterCup carries tabOrig tabSteps ((𝒫 p v recipe).map Prod.snd)
        (ℭ p recipe)) (.inl (.var e.2.2)) a)
    (hW' : ∀ q, portLenW (Dd.prog p) (Dd.segsOf p) q = (portWordAt (𝒲 p) (portAt (Dd.addrOf p) q)).length)
    (hrd : ∀ q ∈ v.2, ∀ i < (Dd.segsOf p q.1).length, (Dd.entOf p q).getD i false = true →
      (decoRd NT Dd p q).getD i false = true →
      ∃ st ∈ startPieces Dd.progOf Dd.addrOf p, readPort (readEnd (Dd.prog p)) st = q ∧
        (portWordAt (𝒲 p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length =
          (((portSegsW (Dd.segsOf p) q).take i).map fun s => (Dd.prog p).len s.1).sum ∧
        (Dd.prog p).len ((portSegsW (Dd.segsOf p) q).getD i (0, false)).1 = 1 ∧
        ∀ w, ((((Dd.prog p).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, w) ∈
          readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2 (nVars (ℭ p recipe))
            (startPieces Dd.progOf Dd.addrOf p) → w ∈ (𝔐 p v).1.map Prod.snd)
    (hretO : ∀ q ∈ 𝒫 p v recipe, ∀ (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
      (y : List (Fin d)), AdmShift (𝓡 p) 𝒜 b ρ (𝒩 p v).1 leaf fr →
      slotVal y q.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT)
        (nodeOL (𝓡 p) outP (𝓦 p) ρ leaf fr (𝒩 p v)) (𝒩 p v).1 0) q.2 →
        (𝒞 p) ρ (𝒩 p v).1 y q.1.2.1 q.1.2.2 (q.1.1.eval leaf fr))
    (hlinkR : ∀ q ∈ 𝒫 p v recipe, Relation.EqvGen (StrandLinkF X (𝒲 p) letterCup carries tabOrig tabSteps
      ((𝒫 p v recipe).map Prod.snd) (ℭ p recipe)) (.inl (.var q.1.2.2)) (.inl (.turn q.2))) :
    inLen (𝒲 p) (nodeExprReadsC X NT TR Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v) = 0 ∧
      LiveStateOKL T hreaders code act inProgram outP X (𝒲 p) letterCup couponOutL carries tabC tabF (Dd.prog p) Ds
        (𝓡 p) (AdmShift (𝓡 p) 𝒜 b) pl (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (decoRd NT Dd p) (Dd.rrOf p) 𝒱 (𝒞 p)
        ρ v.2 (𝒩 p v) (𝔐 p v) := by
  have hx : (𝒩 p v).1 = withReads (fun q => X.letterOf ((portWordAt (𝒲 p) q).headD (0, false)))
      (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p) v.2 (startPieces Dd.progOf Dd.addrOf p)
      (ℭ p recipe) :=
    nodeExprReadsC_owner X NT TR Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v recipe hrec
  refine ⟨by
    show inLen (𝒲 p) (𝒩 p v).1 = 0
    rw [hx, inLen_withReads, hin], ?_⟩
  have hO : outLettersC X (𝒲 p) (𝒩 p v).1 = (rowWord (𝒲 p) (Dd.addrOf p) v.2).map X.letterOf := by
    rw [hx]
    exact outLettersC_withReads X (𝒲 p) (Dd.progOf p).length (Dd.addrOf p) _ (readEnd (Dd.prog p)) v.2 he0 _
      _ hpieces hout
  have hRR : ∀ (ρ' : H) leaf (y : List (Fin d)), 𝒱 ρ' leaf (𝒩 p v).1 y → ReadsRange (𝒩 p v).1 y :=
    fun ρ' leaf y h => readsRange_of_varReadsL outP (varReadTD_some hτ code) h
  have hlt : ∀ e ∈ (𝒫ℛ p v recipe) ++ RD, e.2.2 < nVars (𝒩 p v).1 := fun e he => by
    refine hE.2.2.1 e ?_
    rw [hx3]
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (passCarriedR_sub _ _ _ _ _ _ _ _ recipe 0 0 [] e h)
    · exact List.mem_append_right _ h
  refine liveStateOKL_adm_mono T hreaders code act inProgram outP X (𝒲 p) letterCup couponOutL carries tabC tabF
    (Dd.prog p) Ds (𝓡 p) pl (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (decoRd NT Dd p) (Dd.rrOf p) 𝒱 (𝒞 p)
    (Adm := fun ρ' c leaf fr => ρ' = ρ ∧ AdmShift (𝓡 p) 𝒜 b ρ' c leaf fr) ?_ fun _ _ _ h => ⟨rfl, h⟩
  exact liveOK_ownerVertexL (T := T) (hreaders := hreaders) (code := code) (hr := hr) (act := act) (inProgram := inProgram)
    (outP := outP) (X := X) (ws := 𝒲 p) (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries)
    (tabC := tabC) (tabF := tabF) (tabOrig := tabOrig) (tabSteps := tabSteps) (P := Dd.prog p) (D₀ := Ds)
    (mr := 𝓡 p) (Adm := fun ρ' c leaf fr => ρ' = ρ ∧ AdmShift (𝓡 p) 𝒜 b ρ' c leaf fr)
    (wv := 𝓦 p) (pl := pl) (segs := Dd.segsOf p) (addr := Dd.addrOf p)
    (ent := Dd.entOf p) (rd := decoRd NT Dd p) (rr := Dd.rrOf p) (Rd := 𝒱) (Cr := 𝒞 p) (NT := NT)
    (ra := Dd.raOf p) (cutsAt := Dd.cutsAt p) (segsAt := Dd.segsAt p)
    (cw := cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
    (cv := cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (rail := rail)
    hact1 couponLettersL (fun a => word_eraseDecorated _ a) hrl hcutRail recipe RD ρ _ _ _ v.2 hnd he0 _ hpieces
    hout (𝒩 p v) (𝔐 p v) hx hx3
    (elimStateOKFL_adm_mono T hreaders code hr act inProgram outP X (𝒲 p) letterCup couponOutL carries tabC tabF (Dd.prog p)
      (𝓡 p) (𝓦 p) pl (Dd.segsOf p) (Dd.addrOf p) 𝒱 (𝒞 p) hE fun _ _ _ h => h.2) hcr hW hin hmk htyp htabs hrank hRR
    (fun ρ' leaf y y' h h' => varReadsL_occ outP (varReadTD_none hτ code) h h')
    (fun ρ' leaf fr y hA hR => by
      obtain ⟨rfl, hA⟩ := hA
      exact exists_oracleReadingL outP _ (AccTerm.eval leaf fr) hlt (hsl leaf fr hA) hR)
    (fun ρ' y y' j i g hs h => varCarriedL_congr outP hs h)
    (fun ρ' leaf fr J g hA => ⟨hA.1, admShift_update (𝓡 p) 𝒜 (fun ρ'' c leaf' fr' J' g' h =>
      admTD_update hτ outP ν ρ'' c leaf' fr' J' g' h) b ρ' _ leaf fr J g hA.2⟩)
    (fun ρ' leaf fr _ => by
      rw [readerCounts_rowDenL T hreaders X (𝒲 p) (Dd.prog p) (𝓡 p) outP pl (Dd.segsOf p) (Dd.addrOf p)
        hletters ρ' _ v.2 (𝒩 p v).2.1 hE.1, hO])
    ((𝔐 p v).1.map Prod.snd)
    (fun ρ' leaf fr y t y₀ hA hR hS hR₀ hC hkeep => by
      obtain ⟨rfl, hA⟩ := hA
      exact startVals_agree X (𝒲 p) letterCup Ds (𝒩 p v).1 (𝔐 p v)
        (((𝒫ℛ p v recipe) ++ RD).map fun e => e.2.2) y t y₀ hS (hRR _ leaf y hR)
        (fun i hi => hkeep i fun e he hei => hi (List.mem_map.mpr ⟨e, he, hei⟩))
        (hstartC leaf fr y₀ hA hC))
    hconn hvars hW' hrd (fun q hq ρ' leaf fr y hA => by
      obtain ⟨rfl, hA⟩ := hA
      exact hretO q hq leaf fr y hA) hlinkR

end Owner

end SymPlGH.Record.Direct
