module

public import SymPlGH.Paper.Section14PlusC3CapNames
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapDiscDiag

/-!
# The legs of the cap of a pairing agree, at any closed text (Lemma 14.52, proof of Lemma 14.36)

As `Section14PlusC3LegsAgree` and `Section14PlusC3CapNames`, at any text `c` over any program `ws` whose expansion
closes (the closed text of the disc of the root is the one at which the fold reads its keys): the legs of a bend word
agree where the labels prescribed at mirrored coordinates agree (`plus_legsAgree_of_pres_on`); at the pairing of a
closing whose front is read at a prefix of the coordinates of the pairing (`plusClose_legsAgree_of_pres_on`) and of a
rotation (`plusRotate_legsAgree_of_pres_on`); and at the names of the runs, where the letters of the cap of a closing
are reached from the readers of variables (`plusClose_legsAgree_of_chains_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

attribute [local instance] Classical.propDecidable

/-! ## A front read at a prefix of the coordinates of a pairing -/

section Legs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The part at the cap of a front read at a prefix of the coordinates of a pairing** is read at the coordinates of
the cap, when the front reaches past the cap. -/
theorem tselReadAt_pairFront_take {vals : ℕ → ℕ} {tw : TSel readers} {k m : ℕ} {fr cs : List ℕ}
    (h : TSelReadAt vals tw ((pairFront k fr cs).take m)) (hk : k ≤ fr.length) (hl : k + cs.length ≤ tw.length) :
    TSelReadAt vals ((tw.drop k).take cs.length) cs := by
  have hlen := h.length_eq
  rw [List.length_take] at hlen
  unfold TSelReadAt at h ⊢
  rw [List.map_take, List.map_drop, h, ← List.map_drop, ← List.map_take]
  congr 1
  unfold pairFront
  rw [List.drop_take, List.take_take, List.drop_append_of_le_length (by rw [List.length_take]; omega),
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append,
    show min cs.length (m - k) = cs.length by omega, List.take_left]

end Legs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}
  (hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))) (z : 𝒵)

/-! ## At the root of any closed text -/

/-- **The value at a reader coordinate of the letter `a` is the slot of `a` decoded from the label prescribed there.** -/
theorem plusPresNum_val_on (j : ℕ) (a : Fin (𝐔).letters) (hk : (Expr.kindIdx E).getD j 0 = a.succ) :
    (plusPresNum ws hE hid z j a : ℕ) = valsAt E (plusRootLab ws hE hid z) j := by
  unfold plusPresNum plusRootLab
  exact (valsAt_fillL_reader _ _ _ _ _ _ _ _ _ hk).symm

/-- **Values at two reader coordinates of letters with the same readers agree where the prescribed labels agree.** -/
theorem plus_valsAt_eq_of_pres_on {j j' : ℕ} {a a' : Fin (𝐔).letters}
    (hk : (Expr.kindIdx E).getD j 0 = a.succ) (hk' : (Expr.kindIdx E).getD j' 0 = a'.succ)
    (hrc : (𝐫𝐝) a = (𝐫𝐝) a') (hp : plusRootPres ws hE hid z j = plusRootPres ws hE hid z j') :
    valsAt E (plusRootLab ws hE hid z) j = valsAt E (plusRootLab ws hE hid z) j' := by
  rw [← plusPresNum_val_on X hid z j a hk, ← plusPresNum_val_on X hid z j' a' hk']
  unfold plusPresNum
  rw [hp]
  cases plusRootPres ws hE hid z j' with
  | none => rfl
  | some s =>
      simp only [Option.map_some, Option.getD_some, decSlot]
      simp only at hrc
      split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- **At a reader coordinate off the variables of the text the prescribed label is the name of the run.** -/
theorem plusRootPres_of_reader_on {j : ℕ} (hj : ¬ ∃ i : Fin ps.length, ps.get i = j) {x : Fin (𝐃).letters}
    (hx : (𝐓𝐋𝐔).kindAt 1 E j = .reader x) : plusRootPres ws hE hid z j = some (hid z j) := by
  unfold plusRootPres
  rw [dite_eq_right hj, ite_eq_left ⟨x, hx⟩]

/-- **The legs of a bend word agree at the root of a closed text where the labels prescribed at mirrored coordinates
agree** (as `plus_legsAgree_of_pres`). -/
theorem plus_legsAgree_of_pres_on {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (U : List (Fin (𝐔).letters)) (cb : Fin M.blocks)
    (tw : TSel (𝐫𝐝)) (fv : List ℕ) (ls : List (Fin (𝐔).letters))
    (h : TSelReadAt (valsAt E (plusRootLab ws hE hid z)) tw fv) (hlen : fv.length = 2 * U.length)
    (hls : ls.length = fv.length)
    (hk : ∀ m (hm : m < ls.length), (Expr.kindIdx E).getD (fv.getD m 0) 0 = (ls[m]).succ)
    (hrc : ∀ k < U.length, (ls[k]?).map (𝐫𝐝) = (ls[2 * U.length - 1 - k]?).map (𝐫𝐝))
    (hp : ∀ k < U.length, plusRootPres ws hE hid z (fv.getD k 0) =
      plusRootPres ws hE hid z (fv.getD (2 * U.length - 1 - k) 0)) :
    LegsAgree K ρ U ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw l) cb := by
  refine legsAgree_of_readAt_mirror K (𝐡𝐫) ρ l U cb _ tw fv h hlen fun k hk' => ?_
  have h1 : k < ls.length := by omega
  have h2 : 2 * U.length - 1 - k < ls.length := by omega
  refine plus_valsAt_eq_of_pres_on X hid z (hk k h1) (hk _ h2) ?_ (hp k hk')
  have e := hrc k hk'
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simpa using e

/-- **The legs of the cap of the pairing of a closing agree where the labels prescribed at its mirrored coordinates
agree**, at a closed text, the front being read at a prefix `m` of the coordinates of the pairing that reaches past the
cap. -/
theorem plusClose_legsAgree_of_pres_on {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks)
    {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (w : Word)
    (eD : Expr (𝐔).signature pD (Lm ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ) (m : ℕ)
    (h : TSelReadAt (valsAt E (plusRootLab ws hE hid z)) tw
      ((pairFront Lm.length fr (closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o)).take m))
    (hfr : Lm.length ≤ fr.length) (htw : Lm.length + ((WordNode.dualWord w ++ w).map 𝐥𝐨).length ≤ tw.length)
    (hk : ∀ i (hi : i < ((WordNode.dualWord w ++ w).map 𝐥𝐨).length),
      (Expr.kindIdx E).getD ((closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).getD i 0) 0 =
        (((WordNode.dualWord w ++ w).map 𝐥𝐨)[i]).succ)
    (hp : ∀ k < w.length, plusRootPres ws hE hid z ((closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).getD k 0) =
      plusRootPres ws hE hid z ((closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).getD (2 * w.length - 1 - k) 0)) :
    LegsAgree K ρ (w.map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take ((WordNode.dualWord w ++ w).map 𝐥𝐨).length) l) cb := by
  have hdl : (WordNode.dualWord w).length = w.length := by simp [WordNode.dualWord]
  have hcl : (closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).length = ((WordNode.dualWord w ++ w).map 𝐥𝐨).length := by
    simp [closeCoords, length_readsSlots]
  have hcw : ((WordNode.dualWord w ++ w).map 𝐥𝐨).length = 2 * (w.map 𝐥𝐨).reverse.length := by
    simp [hdl]; omega
  have hr := tselReadAt_pairFront_take h hfr (by rw [hcl]; exact htw)
  rw [hcl] at hr
  refine plus_legsAgree_of_pres_on X hid z K ρ l _ cb _ _ ((WordNode.dualWord w ++ w).map 𝐥𝐨) hr
    (by rw [hcl, hcw]) hcl.symm (fun i hi => hk i hi) ?_ ?_
  · intro k hk'
    simp only [List.length_reverse, List.length_map] at hk' ⊢
    exact plusCapWord_readerCount_mirror X w k hk'
  · intro k hk'
    simp only [List.length_reverse, List.length_map] at hk' ⊢
    exact hp k hk'

/-- **The legs of the cap of the pairing of a rotation agree where the labels prescribed at its mirrored coordinates
agree**, at a closed text, the front being read at a prefix `m` of the coordinates of the pairing that reaches past the
cap. -/
theorem plusRotate_legsAgree_of_pres_on {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks)
    {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (Yr : Word)
    (eD : Expr (𝐔).signature pD (Lm ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ) (m : ℕ)
    (h : TSelReadAt (valsAt E (plusRootLab ws hE hid z)) tw
      ((pairFront Lm.length fr (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o)).take m))
    (hfr : Lm.length ≤ fr.length) (htw : Lm.length + (rotWord (𝐔) 𝐥𝐨 Yr).length ≤ tw.length)
    (hk : ∀ i (hi : i < (rotWord (𝐔) 𝐥𝐨 Yr).length),
      (Expr.kindIdx E).getD ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD i 0) 0 =
        ((rotWord (𝐔) 𝐥𝐨 Yr)[i]).succ)
    (hp : ∀ k < Yr.length, plusRootPres ws hE hid z ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD k 0) =
      plusRootPres ws hE hid z ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD (2 * Yr.length - 1 - k) 0)) :
    LegsAgree K ρ (Yr.map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take (rotWord (𝐔) 𝐥𝐨 Yr).length) l) cb := by
  have hdl : (WordNode.dualWord Yr).length = Yr.length := by simp [WordNode.dualWord]
  have hrw : rotWord (𝐔) 𝐥𝐨 Yr = (WordNode.dualWord Yr ++ Yr).map 𝐥𝐨 := rotWord_eq (𝐔) 𝐥𝐨 Yr
  have hcl : (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).length = (rotWord (𝐔) 𝐥𝐨 Yr).length := by
    rw [hrw]
    unfold rotTermCoords
    rw [List.length_map, length_rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Yr]
    simp [hdl]
    omega
  have hcw : (rotWord (𝐔) 𝐥𝐨 Yr).length = 2 * (Yr.map 𝐥𝐨).reverse.length := by
    rw [hrw]; simp [hdl]; omega
  have hr := tselReadAt_pairFront_take h hfr (by rw [hcl]; exact htw)
  rw [hcl] at hr
  refine plus_legsAgree_of_pres_on X hid z K ρ l _ cb _ _ (rotWord (𝐔) 𝐥𝐨 Yr) hr
    (by rw [hcl, hcw]) hcl.symm (fun i hi => hk i hi) ?_ ?_
  · intro k hk'
    simp only [List.length_reverse, List.length_map] at hk' ⊢
    rw [hrw]
    exact plusCapWord_readerCount_mirror X Yr k hk'
  · intro k hk'
    simp only [List.length_reverse, List.length_map] at hk' ⊢
    exact hp k hk'

/-! ## At the names of the runs -/

set_option maxHeartbeats 4000000 in
/-- **The prescribed labels at the two legs of a letter of a cap are equal at the names of the runs** (Lemma 14.52):
at a cap standing at the position `p` of a text with one start per run, its letter `k` reached by a chain from the
reader of a variable, where the readers at the two legs read letters, the labels prescribed there at the names
`plusHiddenName` of the runs are equal. -/
theorem plusCap_pres_mirror (hone : PlusOneStart X ws c) {p : List Step} {qp : ℕ × Bool}
    (hp : compressedSub c p = some (.cap qp)) {k : ℕ} (hk : k < (portWordAt ws qp).length)
    {a : ℕ × ℕ} {kv : ℕ} {s : List (FlowStep × Bool)} (ha : (a, kv) ∈ varLetters c 0 0)
    (hs : LetterChainOK ws (plusPasses ws) c a s (compressedBase c p 0, (portWordAt ws qp).length - 1 - k))
    {b b' : Fin (𝐔).letters}
    (hb : (Expr.kindIdx E).getD (offAt E p + (3 * k + 3)) 0 = b.succ)
    (hb' : (Expr.kindIdx E).getD (offAt E p + (3 * (2 * (portWordAt ws qp).length - 1 - k) + 3)) 0 = b'.succ) :
    plusRootPres ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z (offAt E p + (3 * k + 3)) =
      plusRootPres ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z
        (offAt E p + (3 * (2 * (portWordAt ws qp).length - 1 - k) + 3)) := by
  have hn := plusCap_names_mirror X (hE := hE) hone z hp hk ha hs
  obtain ⟨hm, hm', -, -⟩ := plusCap_turn_pair X (hE := hE) hp hk
  have hpres : ∀ {j : ℕ} {b : Fin (𝐔).letters}, j ∈ 𝐰𝐜 → (Expr.kindIdx E).getD j 0 = b.succ →
      plusRootPres ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z j =
        some (plusHiddenName ws hE (plusDiscTurns ws hE) z j) := by
    intro j b hj hkj
    have hnv : j ∉ ps := wrapDisc_off_vars X (hE := hE) hj
    have hsome : (Expr.kindIdx E)[j]? = some b.succ := by
      rw [List.getD_eq_getElem?_getD] at hkj
      cases hx : (Expr.kindIdx E)[j]? with
      | none => rw [hx] at hkj; exact absurd hkj.symm (Fin.succ_ne_zero _)
      | some y => rw [hx] at hkj; exact congrArg some hkj
    refine plusRootPres_of_reader_on X _ z ?_ (kindAt_of_kindIdx (𝐓𝐋𝐔) hsome)
    rintro ⟨i, hi⟩
    exact hnv (hi ▸ List.get_mem _ _)
  rw [hpres (List.mem_of_getElem? hm) hb, hpres (List.mem_of_getElem? hm') hb', hn]

set_option maxHeartbeats 4000000 in
/-- **The legs of the cap of the pairing of a closing agree at the names of the runs**, at any closed text (Lemma 14.52,
the hypothesis of `c ≠ 0` at the pairing of a closing): as `plusClose_legsAgree_of_chains`, at the text `c` over `ws`,
the front read at a prefix of the coordinates of the pairing. -/
theorem plusClose_legsAgree_of_chains_on {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks)
    {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (qp : ℕ × Bool)
    (eD : Expr (𝐔).signature pD (Lm ++ ((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨 ++ Rm)))
    (o : ℕ) (tw : TSel (𝐫𝐝)) (fr : List ℕ) (m : ℕ)
    (h : TSelReadAt (valsAt E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z)) tw
      ((pairFront Lm.length fr (closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt ws qp) eD o)).take m))
    (hfr : Lm.length ≤ fr.length)
    (htw : Lm.length + ((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨).length ≤ tw.length)
    (hk : ∀ i (hi : i < ((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨).length),
      (Expr.kindIdx E).getD ((closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt ws qp) eD o).getD i 0) 0 =
        (((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨)[i]).succ)
    (hone : PlusOneStart X ws c) {p' : List Step} (hp : compressedSub c p' = some (.cap qp))
    (hoff : offAt E p' = Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o)
    (hch : ∀ k < (portWordAt ws qp).length, ∃ (a : ℕ × ℕ) (kv : ℕ) (s : List (FlowStep × Bool)),
      (a, kv) ∈ varLetters c 0 0 ∧
        LetterChainOK ws (plusPasses ws) c a s (compressedBase c p' 0, (portWordAt ws qp).length - 1 - k)) :
    LegsAgree K ρ ((portWordAt ws qp).map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take ((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨).length) l)
      cb := by
  have hdl : (WordNode.dualWord (portWordAt ws qp)).length = (portWordAt ws qp).length := by
    simp [WordNode.dualWord]
  have hcapl : ((WordNode.dualWord (portWordAt ws qp) ++ portWordAt ws qp).map 𝐥𝐨).length =
      2 * (portWordAt ws qp).length := by simp [hdl]; omega
  have hcc : ∀ i < 2 * (portWordAt ws qp).length,
      (closeCoords (𝐔) 𝐥𝐨 Lm Rm (portWordAt ws qp) eD o).getD i 0 = offAt E p' + (3 * i + 3) := by
    intro i hi
    unfold closeCoords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      readsSlots_getElem? _ i (by simp [hdl]; omega), Option.map_some, Option.getD_some, hoff]
    omega
  refine plusClose_legsAgree_of_pres_on X _ z K ρ l cb Lm Rm (portWordAt ws qp) eD o tw fr m h hfr htw hk
    fun k hk' => ?_
  obtain ⟨a, kv, s, ha, hs⟩ := hch k hk'
  have hb := hk k (by omega)
  have hb' := hk (2 * (portWordAt ws qp).length - 1 - k) (by omega)
  rw [hcc k (by omega)] at hb ⊢
  rw [hcc _ (by omega)] at hb' ⊢
  exact plusCap_pres_mirror X z hone hp hk' ha hs hb hb'

end SymPlGH.Paper.Section14Record
