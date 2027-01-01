module

public import SymPlGH.Paper.Section14PlusKeyCommGate
public import SymPlGH.Paper.Section14PlusKeyCommCode
public import SymPlGH.Paper.Section14PlusDirCanon
public import SymPlGH.Paper.Section14PlusDiscFamilyRowZero
public import SymPlGH.Paper.Section14PlusCodeRange


/-!
# Congruence of the codes of the fold at the padded canonical directions, through the gate (proof of Lemma 14.36)

The codes of the fold are congruent through the gate, with the codes laid out at the canonical directions padded by
zeros to the length of the directions of Lemma 14.56 (`plusDirCanonP`): two entries of the padded list that agree and do
not vanish are at one index, which is all the reading of the codes uses, since the values of the discs on their sets do
not vanish.

* `plusDirsSucc_inj_of_ne_injOn`, `plusCodeDir_top_inj_of_ne_injOn`, `PlusKeyGateLaws.codes_layout_injOn`: the
  layout of the codes at a list of directions injective off zero;
* `plusKeySumOnT_congr_oldP`, `plusKeySumOnT_congr_allP`: the codes of the fold are label congruences of the sets of
  the keys with the root gate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute



section LayoutInjOn

open SymPlGH.Core (LabelCongruence)

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {A B : Type} {n m r' nP : ℕ} (dirs : Fin m → V) (tops : Fin nP → B) (hP : 0 < nP)

theorem plusDirsSucc_inj_of_ne_injOn (hi : ∀ i j, dirs i = dirs j → dirs i ≠ 0 → i = j) {a b : Fin (m+1)}
    (hne : plusDirsSucc dirs a ≠ 0) (he : plusDirsSucc dirs a = plusDirsSucc dirs b) : a = b := by
  unfold plusDirsSucc at hne he
  split at hne
  · rename_i ha
    rw [dite_eq_left ha] at he
    split at he
    · have hval := congrArg Fin.val (hi _ _ he hne)
      exact Fin.ext hval
    · exact (hne he).elim
  · exact (hne rfl).elim

theorem plusCodeDir_top_inj_of_ne_injOn (hd : ∀ i j, dirs i = dirs j → dirs i ≠ 0 → i = j)
    (ht : Function.Injective tops)
    (a b : Fin r') (ha : a.val < (m+1) * nP) (hb : b.val < (m+1) * nP)
    (hne : plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) a ≠ 0)
    (he : plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) a =
      plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) b)
    (he' : plusCodeTop hP tops a = plusCodeTop hP tops b) : a = b := by
  unfold plusCodeDir at he hne
  have hq := congrArg Fin.val (plusDirsSucc_inj_of_ne_injOn dirs hd hne he)
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hq
  have hr : a.val % nP = b.val % nP := congrArg Fin.val (ht he')
  refine Fin.ext ?_
  calc
    a.val = a.val % nP + nP * (a.val / nP) := (Nat.mod_add_div _ _).symm
    _ = b.val % nP + nP * (b.val / nP) := by rw [hr, hq]
    _ = b.val := Nat.mod_add_div _ _

/-- **A nonzero scalar multiple of the coded direction, and the correct top label, suffice to read the congruence at
an in-range code**, at a list of directions injective off zero. -/
theorem PlusKeyGateLaws.codes_layout_injOn (hd : ∀ i j, dirs i = dirs j → dirs i ≠ 0 → i = j)
    (ht : Function.Injective tops) (hcanon : ∀ j, lineDir K (dirs j) = dirs j)
    {op : A → A → A → A} {S : (Fin n → A) → Prop}
    {top : (Fin n → A) → B} {Vv : (Fin n → A) → V}
    (laws : PlusKeyGateLaws op S top (fun z => lineDir K (Vv z)))
    (code : (Fin n → A) → Fin r')
    (hb : ∀ z, S z → (code z).val < (m+1) * nP)
    (hne : ∀ z, S z → Vv z ≠ 0)
    (hc : ∀ z, S z →
      (∃ c : K, c ≠ 0 ∧ Vv z = c • plusCodeDir hP (Nat.succ_pos _) (plusDirsSucc dirs) (code z)) ∧
      plusCodeTop hP tops (code z) = top z) : LabelCongruence op S code := by
  let dir := plusCodeDir (r' := r') hP (Nat.succ_pos _) (plusDirsSucc dirs)
  have hv : ∀ z, S z → lineDir K (Vv z) = dir (code z) := by
    intro z hz
    obtain ⟨c, hcz, he⟩ := (hc z hz).1
    rw [he, lineDir_smul hcz, plusCodeDir_lineDir dirs hP hcanon]
  refine laws.codes code ?_
  intro a b ha hb'
  have hn := (lineDir_of_ne_zero (K := K) (hne a ha)).1
  rw [hv a ha] at hn
  rw [hv a ha, hv b hb', ← (hc a ha).2, ← (hc b hb').2]
  constructor
  · intro eq
    rw [eq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨htop, hdir⟩
    exact plusCodeDir_top_inj_of_ne_injOn dirs tops hP hd ht _ _ (hb a ha) (hb b hb') hn hdir htop

end LayoutInjOn

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

variable {words : List GroupWordNode}
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

attribute [local instance] Classical.propDecidable

local notation "𝐰" => runWs X Cp r
local notation "𝐊" => plusKinds (concreteCat X) r.program
local notation "𝚫" => plusRunDisc' X H.concrete (plusSeamCands X) x


open SymPlGH.Core (LabelCongruence)
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words
local notation "𝐅" => plusSeamFrZ X (Cp := Cp)
local notation "𝐡𝐢𝐝" => plusHidOn X r ρ.tD

variable {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}


variable (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)



local notation "𝐒" => H.concrete
local notation "𝐨" x => plusFoldText X 𝐒 x
local notation "𝐕𝐥" x => plusRootReadVal X 𝐅 dfl rd x (words := words)
local notation "𝐓𝐩" x => fun r t k ℓ => plusRootTopOn X 𝐅 dfl r (rd x r t).tD k
  ((rd x r t).relabel ℓ) (words := words)
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) => plusTextValOf X (𝐕𝐥 x) (𝐨 x) k
local notation "𝐓𝐨𝐩" => plusKeyTopAt X 𝐅 dfl 𝐒 rd (words := words)
local notation "𝐃𝐢𝐫" => lineDir (routeLetters X).K.K


local notation "𝛚₀" => (((1 : Equiv.Perm 𝐕), (𝐌).readingBlock) : Equiv.Perm 𝐕 × Fin (𝐌).blocks)
local notation "𝐃" => plusRunDisc' X 𝐒 (plusSeamCands X)
local notation "𝐛" => plusRunLeaf X
local notation "𝐬" => plusRunStations' X 𝐒 (plusSeamCands X)
local notation "𝐤𝐲" => fun x : Input D => ((𝐃 x, [], 𝛚₀) : PlusDiscKey X)
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X 𝐅 dfl rd 𝐤𝐲 x (words := words)) (𝐨 x)
local notation "𝐆" => plusGateKeys 𝐃 𝐛 𝐬
local notation "𝐆𝐕" => plusGateVal X 𝐒 𝐃 𝐛 𝐬 𝛚₀ 𝐝𝐕 𝐭𝐎
local notation "𝐃𝐒" => plusDiscSet X 𝐒 words (plusGateDiscVal X 𝐒 𝐃 𝛚₀ 𝐝𝐕 𝐭𝐎)


local notation "𝐦" => plusDirR X Cf finite (plusPortBound X + 1)
local notation "𝐥" => plusDirCanonP X Cf finite (plusPortBound X + 1)
local notation "𝐩" => (Fintype.equivFin 𝐏).symm
local notation "𝐟𝐭" => plusCodeTop hP 𝐩
local notation "𝐟𝐝" => plusCodeDir hP (Nat.succ_pos 𝐦) (plusDirsSucc 𝐥)
local notation "𝐛𝐧𝐝" => (𝐦 + 1) * Fintype.card 𝐏
local notation "𝐝𝐨𝐦" => plusFoldDom X 𝐒 words
local notation "𝐝𝐤" => ((.bend [], [], 𝛚₀) : PlusDiscKey X)
local notation "𝐑𝐏" x => plusRootPos (𝐃 x) 𝐛 (𝐬 x) 𝛚₀

variable (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hp : ∀ x r t, (𝐨 x) = some ⟨r, t⟩ → PlusKeyRootPass X H words φ x (rd x r t))
    {r' : ℕ} (hP : 0 < Fintype.card 𝐏)
    (cd : (x : Input D) → ℕ → (Fin (plusFoldArity X 𝐒 x) → Fin 𝐝) → Fin r')
    (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X 𝐒 x) → Fin 𝐝) → Prop)
    (hQdef : ∀ x i z, Q x i z ↔ 𝐟𝐭 (cd x i z) = 𝐓𝐨𝐩 x ((𝐋' x).getD i 𝐝𝐤) z)

include hmal hfam hp hQdef

set_option maxHeartbeats 4000000 in
/-- A correct, in-range code at an ordinary key respects combination. -/
theorem plusKeySumOnT_congr_oldP (x : Input D) (i : ℕ) (hi : i < (𝐆 x).length) (hlt : i < (𝐋' x).length)
    (hbound : ∀ z, 𝐝𝐨𝐦 x z → 𝐆𝐕 x i z ≠ 0 → (cd x i z).val < 𝐛𝐧𝐝)
    (hcodeQ : ∀ z, 𝐝𝐨𝐦 x z → 𝐆𝐕 x i z ≠ 0 →
      (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐆𝐕 x i z = c • 𝐟𝐝 (cd x i z)) ∧
      (∀ r root, (𝐒.pieces.run x).outcome = some (r,root) → Q x i z)) :
    LabelCongruence φ (𝐃𝐒 x (𝐆 x)[i]) (cd x i) := by
  let _ : Nonempty (Fin (𝐌).blocks) := ⟨(𝐌).readingBlock⟩
  have laws := plusKeySumOnT_gate_laws X H dfl Cf finite rd hmal hfam hp x i hi
  have hn := fun z (hz : 𝐃𝐒 x (𝐆 x)[i] z) =>
    (plusGateSet_iff X 𝐒 words 𝐃 𝐛 𝐬 𝛚₀ 𝐝𝐕 𝐭𝐎 x i hi z).mp hz
  refine PlusKeyGateLaws.codes_layout_injOn 𝐥 𝐩 hP
    (fun _ _ h hne => plusDirCanonP_injOn X Cf finite (plusPortBound X + 1) h hne) (Equiv.injective _)
    (plusDirCanonP_lineDir X Cf finite (plusPortBound X + 1)) laws (cd x i)
    (fun z hz => hbound z (hn z hz).1 (hn z hz).2) (fun z hz => (hn z hz).2) ?_
  intro z hz
  obtain ⟨hv, hq⟩ := hcodeQ z (hn z hz).1 (hn z hz).2
  refine ⟨hv, ?_⟩
  have ho : ∃ r root, (𝐒.pieces.run x).outcome = some (r,root) := by
    rcases h : (𝐒.pieces.run x).outcome with _ | ⟨r,root⟩
    · obtain ⟨-, ℓ, hℓ, -⟩ := hz
      rw [plusFoldNames_none X 𝐒 (plusFoldText_none X 𝐒 h) z] at hℓ
      contradiction
    · exact ⟨r,root,rfl⟩
  obtain ⟨r,root,h⟩ := ho
  have ht := (hQdef x i z).mp (hq r root h)
  rw [List.getD_eq_getElem _ _ hlt] at ht
  rw [plusGateKeys_lt X (K := 0) (r' := 0) 𝐃 𝐛 𝐬 x hlt]
  exact ht

set_option maxHeartbeats 4000000 in
/-- Ordinary keys use their own code correctness. The last key uses the same code as
the root on a preserved subset of the root's support. -/
theorem plusKeySumOnT_congr_allP (x : Input D) (i : ℕ) (hi : i < (𝐆 x).length)
    (hbound : ∀ j, j < (𝐋' x).length → ∀ z, 𝐝𝐨𝐦 x z → 𝐆𝐕 x j z ≠ 0 → (cd x j z).val < 𝐛𝐧𝐝)
    (hgate : ∀ z, 𝐃𝐒 x none z → cd x (𝐋' x).length z = cd x (𝐑𝐏 x) z)
    (hcodeQ : ∀ j, j < (𝐋' x).length → ∀ z, 𝐝𝐨𝐦 x z → 𝐆𝐕 x j z ≠ 0 →
      (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐆𝐕 x j z = c • 𝐟𝐝 (cd x j z)) ∧
      (∀ r root, (𝐒.pieces.run x).outcome = some (r,root) → Q x j z)) :
    LabelCongruence φ (𝐃𝐒 x (𝐆 x)[i]) (cd x i) := by
  let _ : Nonempty (Fin (𝐌).blocks) := ⟨(𝐌).readingBlock⟩
  have hreg := plusKeySumOnT_congr_oldP X H dfl Cf finite rd hmal hfam hp hP cd Q hQdef x
  have hlen : (𝐆 x).length = (𝐋' x).length + 1 := length_plusGateKeys 𝐃 𝐛 𝐬 x
  by_cases ht : i < (𝐋' x).length
  · exact hreg i hi ht (hbound i ht) (hcodeQ i ht)
  have heq : i = (𝐋' x).length := by omega
  subst i
  have h0 : 𝛚₀ ∈ 𝐬 x (𝐃 x) [] := by
    rw [plusRunStations'_root]
    exact plusRunStations_base X
  have hj : (𝐑𝐏 x) < (𝐋' x).length := plusRootPos_lt _ _ _ h0
  have hj' : (𝐑𝐏 x) < (𝐆 x).length := by rw [hlen]; exact Nat.lt_succ_of_lt hj
  have hroot := hreg (𝐑𝐏 x) hj' hj (hbound _ hj) (hcodeQ _ hj)
  have hlast : (𝐆 x)[(𝐋' x).length] = none := plusGateKeys_last X (K := 0) (r' := 0) 𝐃 𝐛 𝐬 x
  have hpr := (plusKeySumOnT_gate_laws X H dfl Cf finite rd hmal hfam hp x (𝐋' x).length hi).pres
  rw [hlast] at hpr ⊢
  have hkey : (𝐆 x)[𝐑𝐏 x] = some (𝐤𝐲 x) :=
    (plusGateKeys_lt X (K := 0) (r' := 0) 𝐃 𝐛 𝐬 x (plusRootPos_lt (𝐃 x) 𝐛 (𝐬 x) h0)).trans
      (congrArg some (plusDiscList_rootPos (𝐃 x) 𝐛 (𝐬 x) h0))
  rw [hkey] at hroot
  exact labelCongruence_transport hroot (fun z hz => ((plusKeySumOnT_gate_iff X H dfl rd x z).mp hz).1)
    (fun _ hz => hz) hpr hgate


set_option maxHeartbeats 4000000 in
/-- **The codes of the fold are label congruences of the sets of the keys with the root gate** (the input `hcongD′`
of Lemma 14.36): at the codes of the query (`plusDirCodes`) of a table keeping the codes below the layout and
returning the one code of the row at the shape `s₀`, at entries with the gate appended after the entries of the list,
of the shape `s₀` with the row `[rootPos]` at every choice, when the codes of the entries of the list are correct. -/
theorem plusKeySumOnT_congr_fold [NeZero r']
    (Sh : DiscShapes (routeLetters X).K.K (𝐌).PRow r')
    (entsG : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
      (listBitEncoding (foldDiscEntryBits Sh.count)))
    (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
    (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r') (s₀ : Fin Sh.count)
    (hout₀ : ∀ v c, out s₀ v [c] = c)
    (hout_lt : ∀ s v cs, (∀ c ∈ cs, c.val < 𝐛𝐧𝐝) → (out s v cs).val < 𝐛𝐧𝐝)
    (hcd : ∀ x t z, cd x t z = plusDirCodes X 𝐒 Sh entsG chooseP out x t z)
    (hG : ∀ x, ∃ (l : List (FoldDiscEntry Sh.count)) (g : FoldDiscEntry Sh.count), entsG.run x = l ++ [g] ∧
      l.length = (𝐋' x).length ∧ g.1 = s₀ ∧ ∀ v : Fin r', g.row v = [𝐑𝐏 x])
    (x : Input D) (i : ℕ) (hi : i < (𝐆 x).length)
    (hcodeQ : ∀ j, j < (𝐋' x).length → ∀ z, 𝐝𝐨𝐦 x z → 𝐆𝐕 x j z ≠ 0 →
      (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐆𝐕 x j z = c • 𝐟𝐝 (cd x j z)) ∧
      (∀ r root, (𝐒.pieces.run x).outcome = some (r,root) → Q x j z)) :
    LabelCongruence φ (𝐃𝐒 x (𝐆 x)[i]) (cd x i) := by
  have hM : 0 < 𝐛𝐧𝐝 := Nat.mul_pos (Nat.succ_pos _) hP
  refine plusKeySumOnT_congr_allP X H dfl Cf finite rd hmal hfam hp hP cd Q hQdef x i hi ?_ ?_ hcodeQ
  · intro j _ z _ _
    rw [hcd]
    exact codeList_getD_lt Sh entsG chooseP out hM hout_lt x (List.ofFn z) j
  · intro z _
    obtain ⟨l, g, hlg, hl, hs, hrow⟩ := hG x
    have h0 : 𝛚₀ ∈ 𝐬 x (𝐃 x) [] := by
      rw [plusRunStations'_root]
      exact plusRunStations_base X
    have hj : (𝐑𝐏 x) < (𝐋' x).length := plusRootPos_lt _ _ _ h0
    rw [hcd, hcd]
    unfold plusDirCodes
    rw [← hl]
    exact codeList_getD_last_single Sh entsG chooseP out x (List.ofFn z) hlg hs hrow (by rw [hl]; exact hj) hout₀

end SymPlGH.Paper.Section14Record
