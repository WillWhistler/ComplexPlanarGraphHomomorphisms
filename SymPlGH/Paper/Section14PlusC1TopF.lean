module

public import SymPlGH.Paper.Section14PlusC1Shape
public import SymPlGH.Paper.Section14PlusC1Entry
public import SymPlGH.Paper.Section14PlusC1ArrCanon
public import SymPlGH.Paper.Section14PlusDiscFamilyBoundHelp
public import SymPlGH.Paper.Section14PlusC1TopTable

/-!
# The table of the lists of the entries of Rule 1 of `D⁺` (proof of Lemma 14.36)

At a shape of an entry of Rule 1, a local label and the codes of the candidate keys inside (hole by hole, station by
station), the list of the entry is the table `c1TopTab` at the arrangement, the right lift and the station of the
shape, the items and tails of the tables at the shape, and the lists `lamTop` of the members of the family of local
matrices that the shape assigns to the local labels (`plusC1TopF`). At the shape of an entry, with its arrangement
code printed with its fronts shortened, it is the table at the arrangement code of the entry (`plusC1TopF_shape`):
shortening the fronts keeps the port, the permutations of the fronts and the number of holes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite

/-- **Shortening the fronts keeps the permutation of the front word of the decoded arrangement.** -/
theorem wordPerm_decodeArr_canon {n : ℕ} (S : CouponSignature n) {H : Type} [Group H] (σ : Fin n → H) :
    ∀ (l : List (ArrItem n)) (t : List (List (Fin n))),
      wordPerm σ (decodeArr S (l.map (arrItemCanon σ)) t).2.1 = wordPerm σ (decodeArr S l t).2.1
  | [], _ => rfl
  | .hole u v p q :: l, t => by
      change wordPerm σ (decodeArr S (ArrItem.hole u (frontCanon σ v) p q :: l.map (arrItemCanon σ)) t).2.1 = _
      simp only [decodeArr, sigTensor, wordPerm_append, wordPerm_decodeArr_canon S σ l t, wordPerm_frontCanon]
  | .leg ws w :: l, t => by
      change wordPerm σ (decodeArr S (ArrItem.leg ws w :: l.map (arrItemCanon σ)) t).2.1 = _
      simp only [decodeArr, sigTensor, wordPerm_append, wordPerm_decodeArr_canon S σ l t]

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
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The right lifts. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The letters of the expansion. -/
local notation "𝐧" => (plusRD X R ex).letters
/-- The signature with mirrors. -/
local notation "𝐄𝐦" => (plusRD X R ex).withMirrors.signature
/-- The items of the reduced arrangements. -/
local notation "𝐈" => C1RItem (plusRD X R ex).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝) (Equiv.Perm 𝐕)
  (plusML X R ex).blocks
/-- The tails of the reduced arrangements. -/
local notation "𝐓𝐥" => C1RTail (plusRD X R ex).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)

variable {N Dn r nb : ℕ} [NeZero r] {Ex : Type} [Fintype Ex] [DecidableEq Ex] (dir : Fin r → (plusML X R ex).PRow)
  (topC : Fin r → (plusTDatum X R ex).Perms) (lamTop : Fin nb → (plusTDatum X R ex).Perms)
  (itemsF : ArrCode 𝐧 → Ex → Equiv.Perm 𝐕 → Fin r → List 𝐈) (tailF : ArrCode 𝐧 → Ex → Equiv.Perm 𝐕 → Fin r → 𝐓𝐥)

/-- **The list of an entry of Rule 1 at a shape**, a local label and the codes of the candidate keys inside (hole by
hole, station by station): the table `c1TopTab` at the arrangement, right lift and station of the shape, the items and
tails of the tables, and the lists `lamTop` of the members assigned by the shape to the local labels. -/
def plusC1TopF (s : PlusC1Code X R ex (N := N) (Dn := Dn) (r := r) (nb := nb) (Ex := Ex)) (l : Fin r)
    (cs : List (Fin r)) : (plusTDatum X R ex).Perms :=
  c1TopTab (𝐓𝐋𝐔) (𝐡𝐫) (plusAct X R ex) dir topC s.2.2.1 s.2.2.2 (c1ArrOf s.1.1).1 (c1ArrOf s.1.1).2
    (itemsF (c1ArrOf s.1.1) s.1.2 s.2.2.1) (tailF (c1ArrOf s.1.1) s.1.2 s.2.2.1) (fun l => lamTop (s.2.1 l)) l
    (fun j b => cs.getD ((j : ℕ) * (plusML X R ex).blocks + (b : ℕ)) 0)

omit [Fintype Ex] [DecidableEq Ex] in
/-- **The list at the shape of an entry is the table at its arrangement code**: at a shape whose cut items are those
of the arrangement code `(a, [[]])` with its fronts shortened, bounded, where the tables of the items and tails do not
change when the code is shortened. -/
theorem plusC1TopF_shape (a : List (ArrItem 𝐧)) (hb : ArrCode.Bnd Dn N (arrCanon (𝐓𝐋𝐔).σ (a, [[]])))
    (hI : ∀ a e ρ, itemsF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = tailF a e ρ)
    (e : Ex) (bk : Fin r → Fin nb) (ρ : Equiv.Perm 𝐕) (c : Fin (plusML X R ex).blocks) (l : Fin r)
    (cs : List (Fin r)) :
    plusC1TopF X R ex dir topC lamTop itemsF tailF
        (((itemsClip (N := N) (Dn := Dn) (arrCanon (𝐓𝐋𝐔).σ (a, [[]])).1, e), bk, ρ, c) :
          PlusC1Code X R ex (N := N) (Dn := Dn) (r := r) (nb := nb) (Ex := Ex)) l cs =
      c1TopTab (𝐓𝐋𝐔) (𝐡𝐫) (plusAct X R ex) dir topC ρ c a [[]] (itemsF (a, [[]]) e ρ) (tailF (a, [[]]) e ρ)
        (fun l => lamTop (bk l)) l (fun j b => cs.getD ((j : ℕ) * (plusML X R ex).blocks + (b : ℕ)) 0) := by
  have hA : c1ArrOf (itemsClip (N := N) (Dn := Dn) (arrCanon (𝐓𝐋𝐔).σ (a, [[]])).1) = arrCanon (𝐓𝐋𝐔).σ (a, [[]]) :=
    c1ArrOf_itemsClip (arrCanon (𝐓𝐋𝐔).σ (a, [[]])).1 hb.1.2 hb.1.1
  unfold plusC1TopF
  simp only
  rw [hA, hI, hT]
  have hrec := c1_recode_structure 𝐄𝐦 (arrItemCanon (𝐓𝐋𝐔).σ) (fun _ v p q => ⟨frontCanon (𝐓𝐋𝐔).σ v, p, q, rfl⟩)
    (fun _ w => ⟨w, rfl⟩) a [[]]
  exact c1TopTab_congr_code (g := fun l => lamTop (bk l)) l
    (fun m b => cs.getD (m * (plusML X R ex).blocks + (b : ℕ)) 0) a [[]] hrec.2.1
    (wordPerm_decodeArr_canon 𝐄𝐦 (𝐓𝐋𝐔).σ a [[]]) hrec.2.2

end SymPlGH.Paper.Section14Record
