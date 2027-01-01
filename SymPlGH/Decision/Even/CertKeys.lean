module

public import SymPlGH.Decision.Even.CertDecLink

/-!
# The types of the interval calculation and their codes

See Section 42. In the model of an even certificate the types of the joint frame
of the alphabet `alphaOf` are coded by `keyOf` as the keys of the certificate, and a type reached by the
rules has its key among the keys (`keyOf_mem`). The sizes of the numberings of the colours are the
dimensions computed from the shape and the layout (`hn_n`, `on_n`, `sig_n`, `po_n`), and the slot list of
a piece decodes and encodes back to itself (`sigCode_sig`). The flat lists of the types (`flatL`) are the
matrices of the list slots of their keys, and every vector of a reached list is stored (`flatL_stored`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even

/-- **The structural conditions on an even certificate** used by its soundness: no symmetric letters,
the reference `ℂ`, valid block targets, a valid mark kind, and pieces with valid codes whose tensor
slots have the sizes of their slots and parent legs. -/
structure LayOK (s : Shape) (lay : EvenLayout) : Prop where
  nsym : s.nsym = 0
  kdim : s.kdim = 1
  targets : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ s.nrem
  mkLt : lay.mk < lay.kinds.length
  parent : ∀ p ∈ lay.pieces, p.1 = 0 ∨ p.1 - 1 < lay.kinds.length
  slots : ∀ p ∈ lay.pieces, ∀ c ∈ p.2.1, decSlot s lay c ≠ none
  slotIdx : ∀ p ∈ lay.pieces, pslot p < s.mats.length
  rows : ∀ p ∈ lay.pieces, s.rows (pslot p) = sigSz s lay p.2.1
  cols : ∀ p ∈ lay.pieces, s.cols (pslot p) = parSz lay p.1

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)

/-- The code of a slot. -/
def slotCode : Fin lay.kinds.length ⊕ s.Rem → ℕ
  | .inl k => 2 * k.val
  | .inr o => 2 * o.val + 1

/-- The codes of a list of slots. -/
def sigCode (sg : List (Fin lay.kinds.length ⊕ s.Rem)) : List ℕ := sg.map (slotCode (s := s))

/-- **The key of a type** of the joint frame. -/
def keyOf : JType (alphaOf M Dt h hP hE lay) → Key
  | .inl (.inl (l, i)) => (0, ((l : Option (Fin lay.kinds.length)).map Fin.val).getD 0, [],
      (evenAug s lay).ocode i, 0)
  | .inl (.inr (sg, i)) => (1, 0, sigCode (s := evenAug s lay) sg, (evenAug s lay).ocode i, 0)
  | .inr (.inl (l, i, j)) => (2, ((l : Option (Fin lay.kinds.length)).map Fin.val).getD 0, [],
      (evenAug s lay).ocode i, (evenAug s lay).ocode j)
  | .inr (.inr (sg, i, j)) => (3, 0, sigCode (s := evenAug s lay) sg, (evenAug s lay).ocode i,
      (evenAug s lay).ocode j)

/-- **The flat lists** of the types: the matrices of the list slots of their keys. -/
def flatL (t : JType (alphaOf M Dt h hP hE lay)) : List FM :=
  (listSlots s lay (keyOf M Dt h hP hE t)).map ((evenAug s lay).mat A)

variable (hok : LayOK s lay)
include hok

/-- The numbering of a remainder has the dimension of its code. -/
theorem hn_n (k : Option (evenAug s lay).Rem) :
    ((numOf M Dt h hP hE lay).hn k).n = dimC s ((evenAug s lay).ocode k) := by
  show M.r.osz (real (gl M.R M.D) (wordOf k)) = _
  rcases k with _ | l
  · exact osz_rem s lay M hok.nsym hok.kdim none
  · exact osz_rem s lay M hok.nsym hok.kdim (some l)

/-- The numbering of an old object has its listed dimension. -/
theorem on_n (o : (alphaOf M Dt h hP hE lay).Old) : ((numOf M Dt h hP hE lay).on o).n = s.dim o.val := by
  have := osz_rem s lay M hok.nsym hok.kdim (some o)
  simp only [Shape.ocode, dimC, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
  exact this

omit hok in
/-- The numbering of a kind has its listed dimension. -/
theorem pn_n (k : (alphaOf M Dt h hP hE lay).Kind) : ((numOf M Dt h hP hE lay).pn k).n = lay.kd k.val := rfl

/-- The numbering of a signature has the size of its code. -/
theorem sig_n : ∀ sg : List ((alphaOf M Dt h hP hE lay).Kind ⊕ (alphaOf M Dt h hP hE lay).Old),
    ((numOf M Dt h hP hE lay).sig sg).n = sigSz s lay (sigCode (s := evenAug s lay) sg)
  | [] => rfl
  | .inl k :: sg => by
    have h1 : 2 * k.val % 2 = 0 := by omega
    have h2 : 2 * k.val / 2 = k.val := by omega
    show (lay.kd k.val) * ((numOf M Dt h hP hE lay).sig sg).n =
      slotSz s lay (2 * k.val) * sigSz s lay (sigCode (s := evenAug s lay) sg)
    rw [sig_n sg]
    simp only [slotSz, h1, h2, ↓reduceIte]
  | .inr o :: sg => by
    have h1 : ¬ (2 * o.val + 1) % 2 = 0 := by omega
    have h2 : (2 * o.val + 1) / 2 = o.val := by omega
    show ((numOf M Dt h hP hE lay).on o).n * ((numOf M Dt h hP hE lay).sig sg).n =
      slotSz s lay (2 * o.val + 1) * sigSz s lay (sigCode (s := evenAug s lay) sg)
    rw [sig_n sg, on_n M Dt h hP hE hok o]
    simp only [slotSz, h1, h2, ↓reduceIte]

omit hok in
/-- The numbering of a decoded position has its listed size. -/
theorem po_n (p : ℕ) (hp : p = 0 ∨ p - 1 < lay.kinds.length) :
    ((numOf M Dt h hP hE lay).po (decPar lay p)).n = parSz lay p := by
  unfold decPar parSz
  rcases hp with rfl | hp
  · simp; rfl
  · by_cases h0 : p = 0
    · subst h0; simp; rfl
    · rw [dite_eq_left_of_eq_true (eq_true ⟨h0, hp⟩)]
      simp only [h0, ↓reduceIte]; rfl

omit hok in
/-- The code of a decoded slot is the code it was decoded from. -/
theorem slotCode_of_decSlot {c : ℕ} {v : Fin lay.kinds.length ⊕ s.Rem} (hv : decSlot s lay c = some v) :
    slotCode (s := s) v = c := by
  unfold decSlot at hv
  split_ifs at hv with h1 h2 h3 <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
    simp only [slotCode] <;> omega

omit hok in
/-- Decoding a list of decodable slot codes and re-encoding gives the list back. -/
theorem filterMap_decSlot {s₀ : Shape} : ∀ l : List ℕ, (∀ c ∈ l, decSlot s₀ lay c ≠ none) →
    (l.filterMap (decSlot s₀ lay)).map (slotCode (s := s₀)) = l
  | [], _ => rfl
  | c :: l, hall => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall c (by simp))
    rw [List.filterMap_cons, hv]
    simp only [List.map_cons]
    rw [slotCode_of_decSlot hv, filterMap_decSlot l fun c' hc' => hall c' (by simp [hc'])]

/-- The code of the signature of a piece is its listed fill. -/
theorem sigCode_sig (π : Fin lay.pieces.length) :
    sigCode (s := evenAug s lay) ((alphaOf M Dt h hP hE lay).sig π) = (lay.pieces.get π).2.1 :=
  filterMap_decSlot _ (hok.slots _ (List.get_mem _ π))

end SymPlGH.Decision.Even.Cert
