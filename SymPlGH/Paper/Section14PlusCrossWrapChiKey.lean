module

public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop

/-!
# The crossings of a crossing wrap by one letter carry the reader of the letter and factor, at `D⁺` (Lemma 14.51)

In the proof of Lemma 14.51 the crossings `χ` of a wrap by one letter `x` with the colour wires of its port are unitary
and respect the numbered parts number by number. At the expansion `D⁺`, with the readers of the colours replaced by
identities (the key value, Rule 2 of the proof of Lemma 14.36), the typed crossings carry the reader of `x` at a number
`j` from their last input letter to their first output letter and these readers factor through them, at labels whose
readers all read `j`. This is the hypothesis `hχ` of `plusWrapP_gate_range`, for the two kinds of crossing wraps:

* `crossXFac_chiGX_reads`, `crossXFac_sideChiGX_reads`: the crossings of a string crossing the branch and of a side,
  at labels whose readers all read `j`;
* `plusChiX_crossXFac`: **a string crossing the branch** (`chiTerm`);
* `plusSideChi_crossXFac`, `plusRotChi_crossXFac`: **the wraps of a rotation** (`rotChi`), for the four cases of the
  sides;
* `plus_unitOf_typed_idOnly`: the typed identity of the port has the value `1` (the hypothesis `hePv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ChiReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

set_option maxHeartbeats 1000000 in
/-- **The crossings of a string of one letter crossing the branch, at labels whose readers all read `j`**
(`crossXFac_chiGX`). -/
theorem crossXFac_chiGX_reads {a c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))} (j : ℕ)
    (hR : ∀ ℓ, R.ConsistentNode laws XR ℓ → CrossAllReads j XR ℓ →
      CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XR ℓ)
    (hD : ∀ ℓ, R.ConsistentNode laws XD ℓ → CrossAllReads j XD ℓ →
      CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XD ℓ) :
    ∀ ℓ, R.ConsistentNode laws (chiGX XR XD) ℓ → CrossAllReads j (chiGX XR XD) ℓ →
      CrossXFac laws (optPos [none, none, none, some j]) (optPos [some j, none, none, none]) (chiGX XR XD) ℓ := by
  intro ℓ hc hr
  have r1 := (crossAllReads_tensor (crossAllReads_comp hr).1).2
  have hB := crossAllReads_comp (crossAllReads_castSource _ (crossAllReads_comp hr).2 _ HEq.rfl)
  have r2 := (crossAllReads_tensor (crossAllReads_tensor hB.1).2).1
  have r3 := (crossAllReads_tensor (crossAllReads_castSource _ hB.2 _ HEq.rfl)).1
  exact crossXFac_chiGX j hc (hR _ hc.1.2.1 r1) (hR _ hc.2.1.1.2.1.1 r2) (hD _ hc.2.1.2.1.1 r3)

/-- **The crossings of the colour wires of one side with a one-letter port, at labels whose readers all read `j`**
(`crossXFac_sideChiGX`). -/
theorem crossXFac_sideChiGX_reads {a c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))} (j : ℕ)
    (hR : ∀ ℓ, R.ConsistentNode laws XR ℓ → CrossAllReads j XR ℓ →
      CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XR ℓ)
    (hD : ∀ ℓ, R.ConsistentNode laws XD ℓ → CrossAllReads j XD ℓ →
      CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XD ℓ) :
    ∀ ℓ, R.ConsistentNode laws (sideChiGX XR XD) ℓ → CrossAllReads j (sideChiGX XR XD) ℓ →
      CrossXFac laws (optPos [none, none, some j]) (optPos [some j, none, none]) (sideChiGX XR XD) ℓ := by
  intro ℓ hc hr
  have r1 := (crossAllReads_tensor (crossAllReads_comp hr).1).2
  have r2 := (crossAllReads_tensor (crossAllReads_castSource _ (crossAllReads_comp hr).2 _ HEq.rfl)).1
  exact crossXFac_sideChiGX j hc (hR _ hc.1.2.1 r1) (hD _ hc.2.1.1 r2)

/-- **Positions at the ends of a word of four letters**: the readers at the last input letter and at the first output
letter, as `crossLastAt` and `crossFirstAt`. -/
theorem crossXFac_lastFirst_four {u v : List (Fin R.letters)} {e : OExpr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e} {α : Type} (W : List α) (j : ℕ) (hu : u.length = 4)
    (hW : W.length = 4)
    (h : CrossXFac laws (optPos [none, none, none, some j]) (optPos [some j, none, none, none]) e ℓ) :
    CrossXFac laws (crossLastAt W j) (crossFirstAt j) e ℓ := by
  refine crossXFac_congr (fun k hk => ?_) (fun k _ => ?_) h
  · rw [hu] at hk
    rcases k with _ | _ | _ | _ | k <;> simp [crossLastAt, optPos, hW] at hk ⊢
  · rcases k with _ | _ | _ | _ | k <;> simp [crossFirstAt, optPos]

/-- The reader of a letter at one position `m` of a word, reading the number `j`. -/
def crossAtPos (m j : ℕ) : ℕ → Option ℕ := fun k => if k = m then some j else none

theorem crossFirstAt_eq (j : ℕ) : crossFirstAt j = crossAtPos 0 j := rfl

theorem appendPosO_none_crossAtPos (w : List (Fin R.letters)) (m j : ℕ) :
    R.appendPosO w (fun _ => none) (crossAtPos m j) = crossAtPos (w.length + m) j := by
  funext k
  unfold RecordDatum.appendPosO crossAtPos
  split_ifs <;> first | rfl | omega

theorem appendPosO_crossAtPos_none (w : List (Fin R.letters)) (m j : ℕ) (hm : m < w.length) :
    R.appendPosO w (crossAtPos m j) (fun _ => none) = crossAtPos m j := by
  funext k
  unfold RecordDatum.appendPosO crossAtPos
  split_ifs <;> first | rfl | omega

/-- **Composites**, at labels whose readers all read `j`. -/
theorem crossXFac_comp_reads {u v w : List (Fin R.letters)} {p m q : ℕ → Option ℕ} {f : OExpr R.signature u v}
    {g : OExpr R.signature v w} (j : ℕ)
    (hf : ∀ ℓ, R.ConsistentNode laws f ℓ → CrossAllReads j f ℓ → CrossXFac laws p m f ℓ)
    (hg : ∀ ℓ, R.ConsistentNode laws g ℓ → CrossAllReads j g ℓ → CrossXFac laws m q g ℓ) :
    ∀ ℓ, R.ConsistentNode laws (Expr.comp f g) ℓ → CrossAllReads j (Expr.comp f g) ℓ →
      CrossXFac laws p q (Expr.comp f g) ℓ := fun _ hc hr =>
  crossXFac_comp hc (hf _ hc.1 (crossAllReads_comp hr).1) (hg _ hc.2.1 (crossAllReads_comp hr).2)

/-- **A first map of value `1` beside**, at labels whose readers all read `j`. -/
theorem crossXFac_tensor_one_left_reads {w u' v' : List (Fin R.letters)} {f : OExpr R.signature w w}
    {p q : ℕ → Option ℕ} {g : OExpr R.signature u' v'} (j : ℕ)
    (hf : ∀ ℓ, R.ConsistentNode laws f ℓ → R.unitOf laws f ℓ = 1)
    (hg : ∀ ℓ, R.ConsistentNode laws g ℓ → CrossAllReads j g ℓ → CrossXFac laws p q g ℓ) :
    ∀ ℓ, R.ConsistentNode laws (Expr.tensor f g) ℓ → CrossAllReads j (Expr.tensor f g) ℓ →
      CrossXFac laws (R.appendPosO w (fun _ => none) p) (R.appendPosO w (fun _ => none) q) (Expr.tensor f g) ℓ :=
  fun _ hc hr => crossXFac_tensor_one_left hc (hf _ hc.1) (hg _ hc.2.1 (crossAllReads_tensor hr).2)

/-- **A second map of value `1` beside**, at labels whose readers all read `j`. -/
theorem crossXFac_tensor_one_right_reads {u v w : List (Fin R.letters)} {g : OExpr R.signature w w}
    {p q : ℕ → Option ℕ} {f : OExpr R.signature u v} (j : ℕ)
    (hg : ∀ ℓ, R.ConsistentNode laws g ℓ → R.unitOf laws g ℓ = 1)
    (hf : ∀ ℓ, R.ConsistentNode laws f ℓ → CrossAllReads j f ℓ → CrossXFac laws p q f ℓ) :
    ∀ ℓ, R.ConsistentNode laws (Expr.tensor f g) ℓ → CrossAllReads j (Expr.tensor f g) ℓ →
      CrossXFac laws (R.appendPosO u p (fun _ => none)) (R.appendPosO v q (fun _ => none)) (Expr.tensor f g) ℓ :=
  fun _ hc hr => crossXFac_tensor_one_right hc (hg _ hc.2.1) (hf _ hc.1 (crossAllReads_tensor hr).1)

/-- **The identity of one letter** carries its reader at `j`. -/
theorem crossXFac_id_reads (a : Fin R.letters) (j : ℕ) :
    ∀ ℓ, R.ConsistentNode laws (Expr.id (S := R.signature) [a]) ℓ →
      CrossAllReads j (Expr.id (S := R.signature) [a]) ℓ →
      CrossXFac laws (crossAtPos 0 j) (crossAtPos 0 j) (Expr.id (S := R.signature) [a]) ℓ := by
  intro ℓ hc _
  refine crossXFac_of_square ?_ ⟨1, by rw [R.unitOf_id laws [a] ℓ hc, Matrix.mul_one]⟩
  rw [R.unitOf_id laws [a] ℓ hc, Matrix.one_mul, Matrix.mul_one]

/-- **Change of positions** on the two words of a map, at labels whose readers all read `j`. -/
theorem crossXFac_congr_reads {u v : List (Fin R.letters)} {p p' q q' : ℕ → Option ℕ} {e : OExpr R.signature u v}
    (j : ℕ) (hp : ∀ k, k < u.length → p k = p' k) (hq : ∀ k, k < v.length → q k = q' k)
    (h : ∀ ℓ, R.ConsistentNode laws e ℓ → CrossAllReads j e ℓ → CrossXFac laws p q e ℓ) :
    ∀ ℓ, R.ConsistentNode laws e ℓ → CrossAllReads j e ℓ → CrossXFac laws p' q' e ℓ :=
  fun ℓ hc hr => crossXFac_congr hp hq (h ℓ hc hr)

/-- **The positions at a letter and at the first letter, as `crossLastAt` and `crossFirstAt`**, the letter being the
last of a word `W`. -/
theorem crossXFac_lastFirst_of_atPos {u v : List (Fin R.letters)} {e : OExpr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e} {α : Type} (W : List α) (m j : ℕ) (hW : W.length = m + 1)
    (h : CrossXFac laws (crossAtPos m j) (crossAtPos 0 j) e ℓ) :
    CrossXFac laws (crossLastAt W j) (crossFirstAt j) e ℓ := by
  refine crossXFac_congr (fun k _ => ?_) (fun k _ => rfl) h
  simp only [crossAtPos, crossLastAt, hW]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- **The gate form of the crossings of a one-letter port**: crossings carrying the reader of the letter from their
last input letter to their first output letter and factoring give the hypothesis on the crossings of the gate of a
crossing wrap (`wrapYGate_fac`) for a string of one letter, the letter read at `j` on both sides and nothing on the
port. -/
theorem crossXFac_gateForm_one {wPT upT : List (Fin R.letters)} {a : Fin R.letters}
    {E : OExpr R.signature (wPT ++ [a]) ([a] ++ upT)} {ℓ : Expr.Labels R.Perms R.readerCount E} {α : Type}
    (W : List α) (j : ℕ) (hW : W.length = wPT.length + 1)
    (h : CrossXFac laws (crossLastAt W j) (crossFirstAt j) E ℓ) (pL pIn : ℕ → Option ℕ) (hpL : pL 0 = some j)
    (hpIn : pIn 0 = some j) :
    ∃ oP : ℕ → Option ℕ,
      R.selAtO laws ([a] ++ upT) (R.appendPosO [a] pL (fun _ => none)) * R.unitOf laws E ℓ *
          R.selAtO laws (wPT ++ [a]) (R.appendPosO wPT oP pIn) =
        R.selAtO laws ([a] ++ upT) (R.appendPosO [a] pL (fun _ => none)) * R.unitOf laws E ℓ ∧
      CrossFac (R.selAtO laws ([a] ++ upT) (R.appendPosO [a] pL (fun _ => none))) (R.unitOf laws E ℓ) := by
  refine ⟨fun _ => none, ?_⟩
  have h' := crossXFac_congr (p' := R.appendPosO wPT (fun _ => none) pIn)
    (q' := R.appendPosO [a] pL (fun _ => none)) (fun k hk => ?_) (fun k hk => ?_) h
  · exact h'
  · simp only [List.length_append, List.length_singleton] at hk
    unfold crossLastAt RecordDatum.appendPosO
    split_ifs with h1 h2 <;> first | rfl | omega | rw [show k - wPT.length = 0 by omega, hpIn]
  · unfold crossFirstAt RecordDatum.appendPosO
    rcases k with _ | k
    · simp [hpL]
    · simp

/-- **Readers reading `j` at labels with the same reader values**: an expression with the reader slots of another and
labels with its reader values reads `j` wherever the other does. -/
theorem crossAllReads_of_labelVals {n n' : ℕ} {S : CouponSignature n} {S' : CouponSignature n'} {G G' : Type}
    {readers : Fin n → ℕ} {readers' : Fin n' → ℕ} {u v : List (Fin n)} {u' v' : List (Fin n')} (j : ℕ)
    (e : Expr S u v) (ℓ : Expr.Labels G readers e) (e' : Expr S' u' v') (ℓ' : Expr.Labels G' readers' e')
    (hs : readSlots e' = readSlots e) (hv : labelVals e' ℓ' = labelVals e ℓ) (h : CrossAllReads j e ℓ) :
    CrossAllReads j e' ℓ' := by
  unfold CrossAllReads valsAt at h ⊢
  rw [hs, hv]
  exact h

end ChiReads

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex
/-- The laws of the typed datum. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
/-- The letters of the expansion. -/
local notation "𝐥𝐨" => plusLo X R ex
/-- The colour of a side. -/
local notation "𝐀" s:max => colourAt X R s false
/-- The dual colour of a side. -/
local notation "𝐀'" s:max => colourAt X R s true

/-- **The colour passing a letter from its left at `D⁺`** (`crossRight` of a one-letter port): the bent crossing of
the read cup of `x`, the entry `E₁` of the table at the crossing of the colour of the side `s` with the dual letter,
and the read cap of `x`. -/
abbrev plusXRE (x : Letter) (s : Bool)
    (E₁ : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, dualLetter x].map 𝐥𝐨)) :
    OExpr (plusRD X R ex).signature (([] ++ ([𝐥𝐨 (𝐀 s)] ++ [𝐥𝐨 x])) ++ []) ([𝐥𝐨 x] ++ [𝐥𝐨 (𝐀 s)]) :=
  crossRightX (crossPinvX (a := 𝐥𝐨 x) (a' := 𝐥𝐨 (dualLetter x)) (c := 𝐥𝐨 (𝐀 s)) (c₁ := 𝐥𝐨 (𝐀 s))
    (plusRC X R ex x) E₁ (plusRK X R ex x))

/-- **The dual colour passing a letter from its left at `D⁺`** (`crossDualExpr` of a one-letter port): the read cup
of the colour, the colour passing `x` from its right by the entry `E₂` of the table, and the read cap of the colour. -/
abbrev plusXDE (x : Letter) (s : Bool)
    (E₂ : OExpr (plusRD X R ex).signature ([x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, x].map 𝐥𝐨)) :
    OExpr (plusRD X R ex).signature ([𝐥𝐨 (𝐀' s)] ++ ([𝐥𝐨 x] ++ [])) ([] ++ ([𝐥𝐨 x] ++ [𝐥𝐨 (𝐀' s)])) :=
  crossDualX (c' := 𝐥𝐨 (𝐀' s)) (plusRC X R ex (𝐀 s))
    (crossLeftX (a := 𝐥𝐨 x) (c := 𝐥𝐨 (𝐀 s)) (c₁ := 𝐥𝐨 (𝐀 s)) E₂) (plusRK X R ex (𝐀 s))

set_option maxHeartbeats 4000000 in
/-- **The typed crossings of a string of one letter crossing the branch, their colour readers replaced, carry the
reader of the letter and factor** (Lemma 14.51, `chiTerm`): at every right lift and at labels whose readers all read
`j`, the readers of the output reading the letter at `j` (the first letter) see only the reader of its input letter at
`j` (the last letter), and factor. -/
theorem plusChiX_crossXFac (x : Letter) (s : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters)
    (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters) (l₁ l₂ : ℕ)
    {E₁ : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, dualLetter x].map 𝐥𝐨)}
    (hE₁ : (plusX X R ex).table l₁ [dualLetter x, 𝐀 s] [𝐀 s, dualLetter x] = some E₁)
    {E₂ : OExpr (plusRD X R ex).signature ([x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, x].map 𝐥𝐨)}
    (hE₂ : (plusX X R ex).table l₂ [x, 𝐀 s] [𝐀 s, x] = some E₂)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (𝐥𝐨 x) = false) (hPx' : P (𝐥𝐨 (dualLetter x)) = false)
    (hPA : P (𝐥𝐨 (𝐀 s)) = true) (hPA' : P (𝐥𝐨 (𝐀' s)) = true)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))))
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P (chiX (plusXRE X R ex x s E₁) (plusXDE X R ex x s E₂)))) (j : ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hchi) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hchi) ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, none, none, some j]) (optPos [some j, none, none, none])
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hchi) ℓ := by
  obtain ⟨XRS, XDS, h1, h2, h3⟩ := exists_sigma_typedImage_chiX_plus X R ex x (𝐀 s) (𝐀' s) s s rfl rfl
    (readDropK P (plusXRE X R ex x s E₁)) (readDropK P (plusXDE X R ex x s E₂)) κ hchi.1.2 hchi.2.2.1
  have hR := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none]) e ℓ) h1.symm
    (plusXRd_crossXFac X R ex x s hy l₁ hE₁ P hPx hPx' hPA hx hx' κ hchi.1.2 j)
  have hD := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none]) e ℓ) h2.symm
    (plusXDd_crossXFac X R ex x s hxo l₂ hE₂ P hPA hPA' κ hchi.2.2.1 j)
  exact transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, none, none, some j]) (optPos [some j, none, none, none]) e ℓ) h3.symm
    (crossXFac_chiGX_reads j hR hD)

/-- The readers at a letter are absorbed by the letter itself: the typed identity of an expression of identities has
the value `1`. -/
theorem plus_unitOf_typed_idOnly {w : List (Fin (plusRD X R ex).letters)} (e : OExpr (plusRD X R ex).signature w w)
    (he : Expr.IdOnly e) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ →
      (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) ℓ = 1 :=
  fun ℓ hc => eq_of_heq (unitOf_idOnly (laws := 𝐥𝐰) _ (idOnly_typedImage (plusTypedImage X R ex) ρ e h he) ℓ hc)

set_option maxHeartbeats 4000000 in
/-- **The typed crossings of the colour wires of a side with a one-letter port, their colour readers replaced, carry the
reader of the letter and factor** (Lemma 14.51, `sideChi` of a side that is a map `β`). -/
theorem plusSideChi_crossXFac (x : Letter) (s : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters)
    (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters) (l₁ l₂ : ℕ)
    {E₁ : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, dualLetter x].map 𝐥𝐨)}
    (hE₁ : (plusX X R ex).table l₁ [dualLetter x, 𝐀 s] [𝐀 s, dualLetter x] = some E₁)
    {E₂ : OExpr (plusRD X R ex).signature ([x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, x].map 𝐥𝐨)}
    (hE₂ : (plusX X R ex).table l₂ [x, 𝐀 s] [𝐀 s, x] = some E₂)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (𝐥𝐨 x) = false) (hPx' : P (𝐥𝐨 (dualLetter x)) = false)
    (hPA : P (𝐥𝐨 (𝐀 s)) = true) (hPA' : P (𝐥𝐨 (𝐀' s)) = true)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))))
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P (sideChiX (plusXRE X R ex x s E₁) (plusXDE X R ex x s E₂))))
    (j : ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hchi) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hchi) ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos 2 j) (crossAtPos 0 j)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hchi) ℓ := by
  obtain ⟨XRS, XDS, h1, h2, h3⟩ := exists_sigma_typedImage_sideChiX_plus X R ex x (𝐀 s) (𝐀' s) s s rfl rfl
    (readDropK P (plusXRE X R ex x s E₁)) (readDropK P (plusXDE X R ex x s E₂)) κ hchi.1.2 hchi.2.1
  have hR := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none]) e ℓ) h1.symm
    (plusXRd_crossXFac X R ex x s hy l₁ hE₁ P hPx hPx' hPA hx hx' κ hchi.1.2 j)
  have hD := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none]) e ℓ) h2.symm
    (plusXDd_crossXFac X R ex x s hxo l₂ hE₂ P hPA hPA' κ hchi.2.1 j)
  have hS := crossXFac_congr_reads (p' := crossAtPos 2 j) (q' := crossAtPos 0 j) j (fun k hk => ?_) (fun k hk => ?_) (crossXFac_sideChiGX_reads j hR hD)
  · exact transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos 2 j) (crossAtPos 0 j) e ℓ) h3.symm hS
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | _ | k <;> simp [crossAtPos, optPos] at hk ⊢
  · rcases k with _ | _ | _ | k <;> simp [crossAtPos, optPos]

set_option maxHeartbeats 4000000 in
/-- **The typed crossings of a wrap of a rotation carry the reader of the letter and factor** (Lemma 14.51, the shape
of `rotChi`): the crossings `eL` of the left side beside the identities `eIR` of the colour wires of the right side,
then the crossings `eR` of the right side beside the identities `eIL` of the colour wires of the left side; when the
typed `eL` carries the reader of the letter from its position `mL` to its first position and the typed `eR` from its
position `mR`, the position of the letter after the colour wires of the right side, to its first position. -/
theorem plusRot_crossXFac {wR wL uL vL uR vR : List (Fin (plusRD X R ex).letters)}
    (eIR : OExpr (plusRD X R ex).signature wR wR) (eL : OExpr (plusRD X R ex).signature uL vL)
    (eR : OExpr (plusRD X R ex).signature uR vR) (eIL : OExpr (plusRD X R ex).signature wL wL)
    (h : uR ++ wL = wR ++ vL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hU : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp (Expr.tensor eIR eL) (castSource h (Expr.tensor eR eIL))))
    (j mL mR : ℕ) (hmR : mR = wR.length) (hmR' : mR < uR.length) (hvR : 0 < vR.length)
    (hL : ∀ hL' : Expr.Untwisted (𝐓𝐋𝐔).σ eL, ∀ ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ eL hL') ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ eL hL') ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos mL j) (crossAtPos 0 j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ eL hL') ℓ)
    (hR : ∀ hR' : Expr.Untwisted (𝐓𝐋𝐔).σ eR, ∀ ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ wL κ) eR hR') ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ wL κ) eR hR') ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos mR j) (crossAtPos 0 j)
        (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ wL κ) eR hR') ℓ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hU) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hU) ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos (wR.length + mL) j) (crossAtPos 0 j)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hU) ℓ := by
  subst hmR
  have hT1 := crossXFac_tensor_one_left_reads j
    (plus_unitOf_typed_idOnly X R ex eIR hIR (leftLift (𝐓𝐋𝐔).σ vL κ) hU.1.1) (hL hU.1.2)
  rw [appendPosO_none_crossAtPos, appendPosO_none_crossAtPos, LiftedLetters.length_word, Nat.add_zero] at hT1
  have hF := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos (wR.length + mL) j) (crossAtPos wR.length j) e ℓ)
    (sigma_typedImage_tensor (plusTypedImage X R ex) κ eIR eL hU.1).symm hT1
  have hU2 : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.tensor eR eIL) := (untwisted_castSource h _).mp hU.2
  have hT2 := crossXFac_tensor_one_right_reads j
    (plus_unitOf_typed_idOnly X R ex eIL hIL κ hU2.2) (hR hU2.1)
  rw [appendPosO_crossAtPos_none _ _ _ (by rw [LiftedLetters.length_word]; exact hmR'),
    appendPosO_crossAtPos_none _ _ _ (by rw [LiftedLetters.length_word]; exact hvR)] at hT2
  have hG0 := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos wR.length j) (crossAtPos 0 j) e ℓ)
    (sigma_typedImage_tensor (plusTypedImage X R ex) κ eR eIL hU2).symm hT2
  have hG := transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos wR.length j) (crossAtPos 0 j) e ℓ)
    (sigma_typedImage_castSrc (plusTypedImage X R ex) κ h _ hU.2).symm hG0
  exact crossXFac_comp_reads j hF hG

/-- Typed images of expressions equal up to their words are equal up to their words. -/
theorem plus_sigma_typedImage_of_sigma {u v u' v' : List (Fin (plusRD X R ex).letters)}
    (e : OExpr (plusRD X R ex).signature u v) (e' : OExpr (plusRD X R ex).signature u' v')
    (he : (⟨u, v, e⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) = ⟨u', v', e'⟩)
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) (h' : Expr.Untwisted (𝐓𝐋𝐔).σ e') :
    (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ e h⟩ : Σ u v, OExpr (𝐓𝐃).signature u v) =
      ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ e' h'⟩ := by
  cases he
  rfl

/-- **The hypothesis `hχ` of `plusWrapP_gate_range` from crossings up to their words** (Lemma 14.51): when the typed
image of an expression `e₀` carries the reader of the letter from its last input letter (the position `m`) to its
first output letter, at labels whose readers all read `j`, so does the typed image of any expression `chiE` of the
words of a crossing wrap equal to `e₀` up to its words, with the positions `crossLastAt` and `crossFirstAt`. -/
theorem plus_hχ_of_sigma {u₀ v₀ : List (Fin (plusRD X R ex).letters)} (e₀ : OExpr (plusRD X R ex).signature u₀ v₀)
    (m j : ℕ) (hm : u₀.length = m + 1) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hΦ : ∀ h₀ : Expr.Untwisted (𝐓𝐋𝐔).σ e₀, ∀ ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ e₀ h₀) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ e₀ h₀) ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos m j) (crossAtPos 0 j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ e₀ h₀) ℓ)
    (x : Letter) {wP up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [𝐥𝐨 x]) ([𝐥𝐨 x] ++ up))
    (hE : (⟨_, _, chiE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) = ⟨_, _, e₀⟩)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ := by
  have hlen : (wP ++ [𝐥𝐨 x]).length = u₀.length := congrArg (fun s => s.1.length) hE
  have h₀ : Expr.Untwisted (𝐓𝐋𝐔).σ e₀ := transfer_sigma (fun _ _ e => Expr.Untwisted (𝐓𝐋𝐔).σ e) hE hchi
  have hW : ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)).length = m + 1 := by
    rw [LiftedLetters.length_word, hlen, hm]
  have hΦ' : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ e₀ h₀) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ e₀ h₀) ℓ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ e₀ h₀) ℓ :=
    fun ℓ hc hr => crossXFac_lastFirst_of_atPos _ m j hW (hΦ h₀ ℓ hc hr)
  exact transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) e ℓ)
    (plus_sigma_typedImage_of_sigma X R ex _ _ hE κ hchi h₀).symm hΦ'

theorem readDropK_rotShape (P : Fin (plusRD X R ex).letters → Bool) {wR wL uL vL uR vR : List (Fin (plusRD X R ex).letters)}
    (eIR : OExpr (plusRD X R ex).signature wR wR) (eL : OExpr (plusRD X R ex).signature uL vL)
    (eR : OExpr (plusRD X R ex).signature uR vR) (eIL : OExpr (plusRD X R ex).signature wL wL)
    (h : uR ++ wL = wR ++ vL) :
    readDropK P (Expr.comp (Expr.tensor eIR eL) (castSource h (Expr.tensor eR eIL))) =
      Expr.comp (Expr.tensor (readDropK P eIR) (readDropK P eL))
        (castSource h (Expr.tensor (readDropK P eR) (readDropK P eIL))) := by
  show Expr.comp (readDropK P (Expr.tensor eIR eL)) (readDropK P (castSource h (Expr.tensor eR eIL))) = _
  rw [readDropK_castSource]
  rfl

/-- The typed identity of the letter carries its reader at `j` from its position `0` to its position `0`. -/
theorem plus_id_crossXFac (x : Letter) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (j : ℕ) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.id (S := (plusRD X R ex).signature) [𝐥𝐨 x])) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (crossAtPos 0 j) (crossAtPos 0 j)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ :=
  crossXFac_id_reads _ j

set_option maxHeartbeats 4000000 in
/-- **The hypothesis `hχ` at a string of one letter crossing the branch** (Lemma 14.51, `chiTerm`): for crossings
`chiE` of the words of a crossing wrap equal up to their words to `chiX` of the colour passing the letter from its left
and of the dual colour passing it, their colour readers replaced. -/
theorem plusChiTerm_hχ (x : Letter) (s : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters)
    (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (𝐥𝐨 x) = false) (hPx' : P (𝐥𝐨 (dualLetter x)) = false)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))))
    (l₁ l₂ : ℕ)
    {E₁ : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, dualLetter x].map 𝐥𝐨)}
    (hE₁ : (plusX X R ex).table l₁ [dualLetter x, 𝐀 s] [𝐀 s, dualLetter x] = some E₁)
    {E₂ : OExpr (plusRD X R ex).signature ([x, 𝐀 s].map 𝐥𝐨) ([𝐀 s, x].map 𝐥𝐨)}
    (hE₂ : (plusX X R ex).table l₂ [x, 𝐀 s] [𝐀 s, x] = some E₂)
    (hPA : P (𝐥𝐨 (𝐀 s)) = true) (hPA' : P (𝐥𝐨 (𝐀' s)) = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (j : ℕ) {wP up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [𝐥𝐨 x]) ([𝐥𝐨 x] ++ up))
    (hE : (⟨_, _, chiE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, readDropK P (chiX (plusXRE X R ex x s E₁) (plusXDE X R ex x s E₂))⟩)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ :=
  plus_hχ_of_sigma X R ex _ 3 j rfl κ (fun h₀ => crossXFac_congr_reads (p' := crossAtPos 3 j) (q' := crossAtPos 0 j) j
    (fun k hk => by
      rw [LiftedLetters.length_word] at hk
      rcases k with _ | _ | _ | _ | k <;> simp [crossAtPos, optPos] at hk ⊢)
    (fun k _ => by rcases k with _ | _ | _ | _ | k <;> simp [crossAtPos, optPos])
    (plusChiX_crossXFac X R ex x s hxo hy l₁ l₂ hE₁ hE₂ P hPx hPx' hPA hPA' hx hx' κ h₀ j)) x chiE hE hchi

set_option maxHeartbeats 4000000 in
/-- **The hypothesis `hχ` at a wrap of a rotation, both sides maps `β`** (Lemma 14.51, `rotChi`): for crossings `chiE` of the words
of a crossing wrap equal up to their words to the crossings of the left side beside the identities `eIR` of the
colour wires of the right side, then those of the right side beside the identities `eIL` of the colour wires of the
left side, their colour readers replaced. -/
theorem plusRotSS_hχ (x : Letter) (sR sL : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters)
    (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (𝐥𝐨 x) = false) (hPx' : P (𝐥𝐨 (dualLetter x)) = false)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))))
    
(l₁R l₂R : ℕ)
    {E₁R : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 sR].map 𝐥𝐨) ([𝐀 sR, dualLetter x].map 𝐥𝐨)}
    (hE₁R : (plusX X R ex).table l₁R [dualLetter x, 𝐀 sR] [𝐀 sR, dualLetter x] = some E₁R)
    {E₂R : OExpr (plusRD X R ex).signature ([x, 𝐀 sR].map 𝐥𝐨) ([𝐀 sR, x].map 𝐥𝐨)}
    (hE₂R : (plusX X R ex).table l₂R [x, 𝐀 sR] [𝐀 sR, x] = some E₂R)
    (hPAR : P (𝐥𝐨 (𝐀 sR)) = true) (hPA'R : P (𝐥𝐨 (𝐀' sR)) = true)    (l₁L l₂L : ℕ)
    {E₁L : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 sL].map 𝐥𝐨) ([𝐀 sL, dualLetter x].map 𝐥𝐨)}
    (hE₁L : (plusX X R ex).table l₁L [dualLetter x, 𝐀 sL] [𝐀 sL, dualLetter x] = some E₁L)
    {E₂L : OExpr (plusRD X R ex).signature ([x, 𝐀 sL].map 𝐥𝐨) ([𝐀 sL, x].map 𝐥𝐨)}
    (hE₂L : (plusX X R ex).table l₂L [x, 𝐀 sL] [𝐀 sL, x] = some E₂L)
    (hPAL : P (𝐥𝐨 (𝐀 sL)) = true) (hPA'L : P (𝐥𝐨 (𝐀' sL)) = true)
    {wR wL : List (Fin (plusRD X R ex).letters)} (eIR : OExpr (plusRD X R ex).signature wR wR)
    (eIL : OExpr (plusRD X R ex).signature wL wL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL)
    (hwR : wR.length = 2) (h : ([𝐥𝐨 (𝐀' sR)] ++ (([] ++ ([𝐥𝐨 (𝐀 sR)] ++ [𝐥𝐨 x])) ++ [])) ++ wL = wR ++ (([] ++ ([𝐥𝐨 x] ++ [𝐥𝐨 (𝐀' sL)])) ++ [𝐥𝐨 (𝐀 sL)]))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (j : ℕ) {wP up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [𝐥𝐨 x]) ([𝐥𝐨 x] ++ up))
    (hE : (⟨_, _, chiE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, readDropK P (Expr.comp (Expr.tensor eIR (sideChiX (plusXRE X R ex x sL E₁L) (plusXDE X R ex x sL E₂L))) (castSource h (Expr.tensor (sideChiX (plusXRE X R ex x sR E₁R) (plusXDE X R ex x sR E₂R)) eIL)))⟩)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ := by
  refine plus_hχ_of_sigma X R ex _ (wR.length + 2) j (by simp [hwR]) κ ?_ x chiE hE hchi
  rw [readDropK_rotShape]
  intro h₀
  exact plusRot_crossXFac X R ex _ _ _ _ h (idOnly_readDropK P eIR hIR) (idOnly_readDropK P eIL hIL) κ h₀ j 2 2
    hwR.symm (by simp) (by simp) (fun h' => plusSideChi_crossXFac X R ex x sL hxo hy l₁L l₂L hE₁L hE₂L P hPx hPx' hPAL hPA'L hx hx' κ h' j) (fun h' => plusSideChi_crossXFac X R ex x sR hxo hy l₁R l₂R hE₁R hE₂R P hPx hPx' hPAR hPA'R hx hx' (leftLift (𝐓𝐋𝐔).σ wL κ) h' j)

set_option maxHeartbeats 4000000 in
/-- **The hypothesis `hχ` at a wrap of a rotation, the right side a map `β`, the left side an identity** (Lemma 14.51, `rotChi`): for crossings `chiE` of the words
of a crossing wrap equal up to their words to the crossings of the left side beside the identities `eIR` of the
colour wires of the right side, then those of the right side beside the identities `eIL` of the colour wires of the
left side, their colour readers replaced. -/
theorem plusRotSN_hχ (x : Letter) (sR : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters)
    (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (𝐥𝐨 x) = false) (hPx' : P (𝐥𝐨 (dualLetter x)) = false)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))))
    
(l₁R l₂R : ℕ)
    {E₁R : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 sR].map 𝐥𝐨) ([𝐀 sR, dualLetter x].map 𝐥𝐨)}
    (hE₁R : (plusX X R ex).table l₁R [dualLetter x, 𝐀 sR] [𝐀 sR, dualLetter x] = some E₁R)
    {E₂R : OExpr (plusRD X R ex).signature ([x, 𝐀 sR].map 𝐥𝐨) ([𝐀 sR, x].map 𝐥𝐨)}
    (hE₂R : (plusX X R ex).table l₂R [x, 𝐀 sR] [𝐀 sR, x] = some E₂R)
    (hPAR : P (𝐥𝐨 (𝐀 sR)) = true) (hPA'R : P (𝐥𝐨 (𝐀' sR)) = true)
    {wR wL : List (Fin (plusRD X R ex).letters)} (eIR : OExpr (plusRD X R ex).signature wR wR)
    (eIL : OExpr (plusRD X R ex).signature wL wL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL)
    (hwR : wR.length = 2) (h : ([𝐥𝐨 (𝐀' sR)] ++ (([] ++ ([𝐥𝐨 (𝐀 sR)] ++ [𝐥𝐨 x])) ++ [])) ++ wL = wR ++ [𝐥𝐨 x])
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (j : ℕ) {wP up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [𝐥𝐨 x]) ([𝐥𝐨 x] ++ up))
    (hE : (⟨_, _, chiE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, readDropK P (Expr.comp (Expr.tensor eIR (Expr.id (S := (plusRD X R ex).signature) [𝐥𝐨 x])) (castSource h (Expr.tensor (sideChiX (plusXRE X R ex x sR E₁R) (plusXDE X R ex x sR E₂R)) eIL)))⟩)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ := by
  refine plus_hχ_of_sigma X R ex _ (wR.length + 0) j (by simp [hwR]) κ ?_ x chiE hE hchi
  rw [readDropK_rotShape]
  intro h₀
  exact plusRot_crossXFac X R ex _ _ _ _ h (idOnly_readDropK P eIR hIR) (idOnly_readDropK P eIL hIL) κ h₀ j 0 2
    hwR.symm (by simp) (by simp) (fun h' => plus_id_crossXFac X R ex x κ j h') (fun h' => plusSideChi_crossXFac X R ex x sR hxo hy l₁R l₂R hE₁R hE₂R P hPx hPx' hPAR hPA'R hx hx' (leftLift (𝐓𝐋𝐔).σ wL κ) h' j)

set_option maxHeartbeats 4000000 in
/-- **The hypothesis `hχ` at a wrap of a rotation, the right side an identity, the left side a map `β`** (Lemma 14.51, `rotChi`): for crossings `chiE` of the words
of a crossing wrap equal up to their words to the crossings of the left side beside the identities `eIR` of the
colour wires of the right side, then those of the right side beside the identities `eIL` of the colour wires of the
left side, their colour readers replaced. -/
theorem plusRotNS_hχ (x : Letter) (sL : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters)
    (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (𝐥𝐨 x) = false) (hPx' : P (𝐥𝐨 (dualLetter x)) = false)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))))
    
(l₁L l₂L : ℕ)
    {E₁L : OExpr (plusRD X R ex).signature ([dualLetter x, 𝐀 sL].map 𝐥𝐨) ([𝐀 sL, dualLetter x].map 𝐥𝐨)}
    (hE₁L : (plusX X R ex).table l₁L [dualLetter x, 𝐀 sL] [𝐀 sL, dualLetter x] = some E₁L)
    {E₂L : OExpr (plusRD X R ex).signature ([x, 𝐀 sL].map 𝐥𝐨) ([𝐀 sL, x].map 𝐥𝐨)}
    (hE₂L : (plusX X R ex).table l₂L [x, 𝐀 sL] [𝐀 sL, x] = some E₂L)
    (hPAL : P (𝐥𝐨 (𝐀 sL)) = true) (hPA'L : P (𝐥𝐨 (𝐀' sL)) = true)
    {wR wL : List (Fin (plusRD X R ex).letters)} (eIR : OExpr (plusRD X R ex).signature wR wR)
    (eIL : OExpr (plusRD X R ex).signature wL wL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL)
    (hwR : wR.length = 0) (h : [𝐥𝐨 x] ++ wL = wR ++ (([] ++ ([𝐥𝐨 x] ++ [𝐥𝐨 (𝐀' sL)])) ++ [𝐥𝐨 (𝐀 sL)]))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (j : ℕ) {wP up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [𝐥𝐨 x]) ([𝐥𝐨 x] ++ up))
    (hE : (⟨_, _, chiE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, readDropK P (Expr.comp (Expr.tensor eIR (sideChiX (plusXRE X R ex x sL E₁L) (plusXDE X R ex x sL E₂L))) (castSource h (Expr.tensor (Expr.id (S := (plusRD X R ex).signature) [𝐥𝐨 x]) eIL)))⟩)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ := by
  refine plus_hχ_of_sigma X R ex _ (wR.length + 2) j (by simp [hwR]) κ ?_ x chiE hE hchi
  rw [readDropK_rotShape]
  intro h₀
  exact plusRot_crossXFac X R ex _ _ _ _ h (idOnly_readDropK P eIR hIR) (idOnly_readDropK P eIL hIL) κ h₀ j 2 0
    hwR.symm (by simp) (by simp) (fun h' => plusSideChi_crossXFac X R ex x sL hxo hy l₁L l₂L hE₁L hE₂L P hPx hPx' hPAL hPA'L hx hx' κ h' j) (fun h' => plus_id_crossXFac X R ex x (leftLift (𝐓𝐋𝐔).σ wL κ) j h')

set_option maxHeartbeats 4000000 in
/-- **The hypothesis `hχ` at a wrap of a rotation, both sides identities** (Lemma 14.51, `rotChi`): for crossings `chiE` of the words
of a crossing wrap equal up to their words to the crossings of the left side beside the identities `eIR` of the
colour wires of the right side, then those of the right side beside the identities `eIL` of the colour wires of the
left side, their colour readers replaced. -/
theorem plusRotNN_hχ (x : Letter) (P : Fin (plusRD X R ex).letters → Bool)
    
    {wR wL : List (Fin (plusRD X R ex).letters)} (eIR : OExpr (plusRD X R ex).signature wR wR)
    (eIL : OExpr (plusRD X R ex).signature wL wL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL)
    (hwR : wR.length = 0) (h : [𝐥𝐨 x] ++ wL = wR ++ [𝐥𝐨 x])
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (j : ℕ) {wP up : List (Fin (plusRD X R ex).letters)}
    (chiE : OExpr (plusRD X R ex).signature (wP ++ [𝐥𝐨 x]) ([𝐥𝐨 x] ++ up))
    (hE : (⟨_, _, chiE⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, readDropK P (Expr.comp (Expr.tensor eIR (Expr.id (S := (plusRD X R ex).signature) [𝐥𝐨 x])) (castSource h (Expr.tensor (Expr.id (S := (plusRD X R ex).signature) [𝐥𝐨 x]) eIL)))⟩)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∀ ℓχ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ →
      CrossXFac (𝐥𝐰) (crossLastAt ((𝐓𝐋𝐔).word (wP ++ [𝐥𝐨 x]) (leftLift (𝐓𝐋𝐔).σ (wP ++ [𝐥𝐨 x]) κ)) j)
        (crossFirstAt j) (LiftedLetters.typedImage (plusTypedImage X R ex) κ chiE hchi) ℓχ := by
  refine plus_hχ_of_sigma X R ex _ (wR.length + 0) j (by simp [hwR]) κ ?_ x chiE hE hchi
  rw [readDropK_rotShape]
  intro h₀
  exact plusRot_crossXFac X R ex _ _ _ _ h (idOnly_readDropK P eIR hIR) (idOnly_readDropK P eIL hIL) κ h₀ j 0 0
    hwR.symm (by simp) (by simp) (fun h' => plus_id_crossXFac X R ex x κ j h') (fun h' => plus_id_crossXFac X R ex x (leftLift (𝐓𝐋𝐔).σ wL κ) j h')

end Plus

end SymPlGH.Paper.Section14Record
