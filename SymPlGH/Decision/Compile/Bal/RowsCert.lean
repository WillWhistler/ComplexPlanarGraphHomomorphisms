module

public import SymPlGH.Decision.Compile.Bal.RowsWord
public import SymPlGH.Decision.Compile.Bal.RowsCoh
public import SymPlGH.Decision.Compile.Bal.RowsLit

/-!
# The physical literals of a certificate in row form

Section 43 and the clause (I) of the encoding identities (`intwReq`): every image
`(g, t, X, Y)` of the layout is a generator `g` of the whole category whose reading intertwines the
encodings of the words `X`, `Y` with the literal slot `t`. Through a letter map `φ` from literal letters
into the general letters of a model:

* `image_intw`: the generator of an image intertwines the encodings of the right-nested words of its
  codes with its literal slot, which has the literal sizes of these words;
* `PhysBase`: the physical literals are the literal slots of the images and their adjoints, on every
  bracketing of literal words whose letters have the codes of the image;
* `physBase_generated`: each physical literal intertwines with a generated map (the generator between
  coherence maps, `litGen_canon`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsCert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok RowsEnc RowsCoh RowsLit
open SymPlGH.Decision.Spaces.Pair (wmap)

/-! ### Words of codes -/

section Codes

variable {s : Shape}

/-- Decoding the index of a letter returns the letter. -/
theorem decG_gidx (x : s.Sym ⊕ s.Rem) : s.decG (s.gidx x) = some x := by
  rcases x with a | l
  · simp [Shape.decG, Shape.gidx, a.isLt]
  · have h1 : ¬ s.nsym + l.val < s.nsym := by omega
    have h2 : s.nsym + l.val - s.nsym < s.nrem := by simp
    simp only [Shape.decG, Shape.gidx, h1, ↓reduceDIte, h2]
    congr
    simp

/-- Decoding the code of a letter gives the letter. -/
theorem decG0_mcode (x : s.Sym ⊕ s.Rem) : s.decG0 (mcode x) = some x := by
  simp [Shape.decG0, mcode, decG_gidx]

/-- The right-nested word of a list of letters is its canonical word. -/
theorem rnest_map_some {α : Type} : ∀ l : List α, rnest (l.map some) = canonL l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have h := rnest_map_some (b :: l)
    simp only [List.map_cons] at h ⊢
    rw [rnest, h]
    rfl

/-- The canonical general word of a list of letter codes is the right-nested word of the letters. -/
theorem canonG_map (l : List (s.Sym ⊕ s.Rem)) : s.canonG (l.map mcode) = canonL l := by
  rw [Shape.canonG, List.map_map]
  have : (s.decG0 ∘ mcode) = some := funext decG0_mcode
  rw [this, rnest_map_some]

/-- Renaming the letters of a right-nested word is right-nesting the renamed list. -/
theorem wmap_canonL {L L' : Type} (φ : L → L') : ∀ l : List L, wmap φ (canonL l) = canonL (l.map φ)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    show Word.tensor _ (wmap φ (canonL (b :: l))) = _
    rw [wmap_canonL φ (b :: l)]
    rfl

/-- The letter list of a renamed word is the renamed letter list. -/
theorem wlistL_wmap {L L' : Type} (φ : L → L') : ∀ W : Word L, wlistL (wmap φ W) = (wlistL W).map φ
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by simp [wlistL, wlistL_wmap φ X, wlistL_wmap φ Y]

end Codes

/-! ### Products of token lists -/

/-- If `a` evaluates to an `r × n` matrix, `b` to an `n' × c` matrix, and the product token on `a
    ++ b` has a result, then `n = n'` and the result is the flat product `r × c` matrix. -/
theorem ev_mul_inv {mat : ℕ → FM} {rows cols : ℕ → ℕ} {a b : List MTok} {r n n' c : ℕ} {A B : FM}
    (ha : Ev mat rows cols a (r, n, A)) (hb : Ev mat rows cols b (n', c, B)) {x y : ℕ}
    {w : ℕ × ℕ × FM} (h : mres (fOps mat) rows cols (a ++ b ++ [(2, x, y)]) = some w) :
    n = n' ∧ w = (r, c, fmul r n c A B) := by
  unfold mres at h
  rw [List.foldl_append, List.foldl_append, ha, hb] at h
  by_cases hn : n = n'
  · subst hn
    simp [mstep, fOps] at h
    exact ⟨rfl, h.symm⟩
  · simp [mstep, hn] at h

/-! ### Encodings of words of codes in a model -/

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {L : List (ℕ × ℕ)} {P : (s.Sym ⊕ s.Rem) → Prop}

local notation "v" => s.view
local notation "ev" => Ev (s.mat A) s.rows s.cols
local notation "dm" => M.r.dim
local notation "Gw" => real (gl M.R M.D)
local notation "wsE" => SymPlGH.Decision.Diagram.wsize (nLe L)

/-- The size of the canonical word of a list is the size of its codes, or the reference dimension
    for the empty list. -/
theorem osz_canonL : ∀ l : List (s.Sym ⊕ s.Rem), M.r.osz (Gw (canonL l)) =
    if l = [] then s.kdim else szL dm (l.map mcode)
  | [] => by
    show szL dm (M.r.ol (𝟙_ M.C)) = _
    rw [M.r.ol_unit, M.u_eq]; simp [dim_zero M]
  | x :: l => by simp [FlatCat.osz, ol_canonL M (x :: l) (List.cons_ne_nil _ _)]

/-- **The encoding tokens of a word of codes evaluate to its encoding in the model** (the empty word is
encoded by `η̂`). -/
theorem encOf_ev (hE : EncSizes L P) (eta : ℕ) (her : s.rows eta = s.kdim) (hec : s.cols eta = 1) :
    ∀ l : List (s.Sym ⊕ s.Rem), (∀ x ∈ l, P x) →
      ev (encOf v L eta (l.map mcode)).1.1 (M.r.osz (Gw (canonL l)), wsE (canonL l),
        wenc M.r (gl M.R M.D) (nLe L) (jLe' A L) (s.mat A eta) (canonL l)) ∧
      (encOf v L eta (l.map mcode)).2.1.2.2 = wsE (canonL l)
  | [], _ => by
    refine ⟨ev_congr (ev_mat eta 0) ?_, rfl⟩
    rw [her, hec, osz_canonL M]
    rfl
  | x :: l, hl => by
    obtain ⟨-, -, -, h4, -, h6⟩ := encOf_ok M eta hE l x (hl x List.mem_cons_self)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine ⟨ev_congr h6 ?_, h4⟩
    rw [osz_canonL M]
    simp

/-- The two intertwining identities of every listed image are required. -/
theorem mem_intwReq {lay : RowsLayout} {g : Image} (hg : g ∈ lay.2.2.2.2.1) :
    ([(0, g.1, 0)] ++ (encOf v lay.1.2.2.2.2 lay.1.1 g.2.2.1).1.1 ++ [(2, 0, 0)],
        (encOf v lay.1.2.2.2.2 lay.1.1 g.2.2.2).1.1 ++ [(0, g.2.1, 0), (2, 0, 0)]) ∈ intwReq v lay ∧
      ([(0, g.1, 0), (4, 0, 0)] ++ (encOf v lay.1.2.2.2.2 lay.1.1 g.2.2.2).1.1 ++ [(2, 0, 0)],
        (encOf v lay.1.2.2.2.2 lay.1.1 g.2.2.1).1.1 ++ [(0, g.2.1, 0), (4, 0, 0), (2, 0, 0)]) ∈ intwReq v lay := by
  constructor <;> exact List.mem_flatMap.2 ⟨g, hg, by simp⟩

variable {Dt : M.WData}

/-- **The generator of an image intertwines the encodings of its words with its literal slot**
(clause (I)), and the literal slot has the literal sizes of the words. -/
theorem image_intw (hEx : s.Extra A) (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) {lay : RowsLayout}
    (hE : EncSizes lay.1.2.2.2.2 P) (her : s.rows lay.1.1 = s.kdim) (hec : s.cols lay.1.1 = 1)
    (hI : ∀ e ∈ intwReq v lay, e ∈ s.extra) {g : Image} (hg : g ∈ lay.2.2.2.2.1)
    {e : List ℕ × List ℕ × ℕ} (he : e ∈ s.catGens) (he1 : e.2.2 = g.1) (he2 : s.canonG e.1 = s.canonG g.2.2.1)
    (he3 : s.canonG e.2.1 = s.canonG g.2.2.2) {lx ly : List (s.Sym ⊕ s.Rem)} (hx : lx.map mcode = g.2.2.1)
    (hy : ly.map mcode = g.2.2.2) (hPx : ∀ x ∈ lx, P x) (hPy : ∀ x ∈ ly, P x) :
    ∃ f : Gw (canonL lx) ⟶ Gw (canonL ly), f ∈ Dt.G (canonL lx) (canonL ly) ∧
      s.rows g.2.1 = SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL ly) ∧
      s.cols g.2.1 = SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL lx) ∧
      Intw M.r (SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL lx))
        (SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL ly))
        (wenc M.r (gl M.R M.D) (nLe lay.1.2.2.2.2) (jLe' A lay.1.2.2.2.2) (s.mat A lay.1.1) (canonL lx))
        (wenc M.r (gl M.R M.D) (nLe lay.1.2.2.2.2) (jLe' A lay.1.2.2.2.2) (s.mat A lay.1.1) (canonL ly)) f
        (s.mat A g.2.1) := by
  have hX : s.canonG e.1 = canonL lx := by rw [he2, ← hx, canonG_map]
  have hY : s.canonG e.2.1 = canonL ly := by rw [he3, ← hy, canonG_map]
  obtain ⟨hr, hc, hf⟩ := hck.slots.catGen e he
  rw [hY, he1] at hr
  rw [hX, he1] at hc
  rw [hX, hY, he1] at hf
  set f := (M.ofR (s.mat A g.1) : Gw (canonL lx) ⟶ Gw (canonL ly)) with hfdef
  have hrf : M.r.read f = s.mat A g.1 := M.read_ofR hf
  have hmem : f ∈ Dt.G (canonL lx) (canonL ly) :=
    (hD.G _ _ f).2 ⟨e, he, hX.symm, hY.symm, by rw [hrf, he1]⟩
  obtain ⟨EX, -⟩ := encOf_ev M hE lay.1.1 her hec lx hPx
  obtain ⟨EY, -⟩ := encOf_ev M hE lay.1.1 her hec ly hPy
  rw [hx] at EX
  rw [hy] at EY
  obtain ⟨h1, h2⟩ := mem_intwReq (lay := lay) hg
  -- the first identity
  have L1 := ev_mul (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) g.1 0) hr hc) EX 0 0
  obtain ⟨G, hG, -⟩ := extra_right hEx (hI _ h1) L1
  obtain ⟨hn, hw⟩ := ev_mul_inv EY (ev_mat (g.2.1) 0) (x := 0) (y := 0) (by simpa using hG)
  simp only [Prod.mk.injEq] at hw
  obtain ⟨-, hcol, -⟩ := hw
  have R1 := ev_mul EY
    (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) g.2.1 0) hn.symm hcol.symm) 0 0
  obtain ⟨-, -, hv1⟩ := extra_of_ev hEx (hI _ h1) L1 (by simpa using R1)
  have hbt : Boxed (SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL ly))
      (SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL lx)) (s.mat A g.2.1) := by
    rw [hn, hcol]; exact boxed_mat _
  rw [fbox_of_boxed (boxed_fmul _ _ _ _ _), fbox_of_boxed (boxed_fmul _ _ _ _ _)] at hv1
  -- the second identity
  have L2 := ev_mul (ev_adj (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) g.1 0) hr hc) 0 0)
    EY 0 0
  have R2 := ev_mul EX (ev_adj (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) g.2.1 0)
    hn.symm hcol.symm) 0 0) 0 0
  obtain ⟨-, -, hv2⟩ := extra_of_ev hEx (hI _ h2) (by simpa using L2) (by simpa using R2)
  rw [fbox_of_boxed (boxed_fmul _ _ _ _ _), fbox_of_boxed (boxed_fmul _ _ _ _ _)] at hv2
  refine ⟨f, hmem, hn.symm, hcol.symm, hbt, ?_, ?_⟩
  · rw [hrf]; exact hv1
  · rw [hrf]; exact hv2

/-- **Coherence maps around an intertwining map**: a generated map between the right-nested words of
two letter lists, intertwining with `t`, gives a generated map intertwining with `t` between any words with
these letters. -/
theorem wrap_coh {nL' : s.Sym ⊕ s.Rem → ℕ} {jL' : s.Sym ⊕ s.Rem → FM} {η : FM}
    (hW : WordEnc M.r (gl M.R M.D) nL' jL' η) {X' Y' : Word (s.Sym ⊕ s.Rem)} {lx ly : List (s.Sym ⊕ s.Rem)}
    (hX : wlistL X' = lx) (hY : wlistL Y' = ly) {f₀ : Gw (canonL lx) ⟶ Gw (canonL ly)}
    (hf₀ : Generated M.d Dt.G f₀) {t : FM}
    (hi : Intw M.r (SymPlGH.Decision.Diagram.wsize nL' (canonL lx)) (SymPlGH.Decision.Diagram.wsize nL' (canonL ly))
      (wenc M.r (gl M.R M.D) nL' jL' η (canonL lx)) (wenc M.r (gl M.R M.D) nL' jL' η (canonL ly)) f₀ t) :
    ∃ f : Gw X' ⟶ Gw Y', Generated M.d Dt.G f ∧
      Intw M.r (SymPlGH.Decision.Diagram.wsize nL' X') (SymPlGH.Decision.Diagram.wsize nL' Y')
        (wenc M.r (gl M.R M.D) nL' jL' η X') (wenc M.r (gl M.R M.D) nL' jL' η Y') f t := by
  have c₁ : Coh nL' (fun _ _ _ => False) X' (canonL lx) := coh_of_wlistL (by rw [wlistL_canonL, hX])
  have c₂ : Coh nL' (fun _ _ _ => False) (canonL ly) Y' := coh_of_wlistL (by rw [wlistL_canonL, hY])
  obtain ⟨g₁, hg₁, hi₁⟩ := exists_generated_of_lit (G := Dt.G) hW (fun _ _ _ h => h.elim) c₁.2
  obtain ⟨g₂, hg₂, hi₂⟩ := exists_generated_of_lit (G := Dt.G) hW (fun _ _ _ h => h.elim) c₂.2
  refine ⟨g₁ ≫ f₀ ≫ g₂, Generated.comp hg₁ (Generated.comp hf₀ hg₂), ?_⟩
  have h := (hi₁.comp hi).comp hi₂
  have hb := hi.1
  rw [c₂.1] at hb
  have e : fmul (SymPlGH.Decision.Diagram.wsize nL' Y') (SymPlGH.Decision.Diagram.wsize nL' (canonL ly))
      (SymPlGH.Decision.Diagram.wsize nL' X') (fid (SymPlGH.Decision.Diagram.wsize nL' (canonL ly)))
      (fmul (SymPlGH.Decision.Diagram.wsize nL' (canonL ly)) (SymPlGH.Decision.Diagram.wsize nL' (canonL lx))
        (SymPlGH.Decision.Diagram.wsize nL' X') t (fid (SymPlGH.Decision.Diagram.wsize nL' X'))) = t := by
    rw [c₁.1, fmul_fid_right hi.1, c₂.1, fmul_fid_left hb]
  rw [e] at h
  rw [← Category.assoc]
  exact h

end Model

/-! ### The physical literals -/

section Phys

variable {s : Shape} (A : ℕ → FM) (lay : RowsLayout) {Λ κ : Type} (nL : Λ ⊕ κ → ℕ)
  (φ : Λ ⊕ κ → s.Sym ⊕ s.Rem)

local notation "ws" => SymPlGH.Decision.Diagram.wsize nL

/-- **The physical literals of a certificate in row form**: the literal slot of every image and its
adjoint, on every word whose letters have the codes of the image. -/
def PhysBase (X Y : Word (Λ ⊕ κ)) (t : FM) : Prop :=
  ∃ g ∈ lay.2.2.2.2.1,
    ((wlistL X).map (mcode ∘ φ) = g.2.2.1 ∧ (wlistL Y).map (mcode ∘ φ) = g.2.2.2 ∧
        t = fbox (ws Y) (ws X) (s.mat A g.2.1)) ∨
      ((wlistL Y).map (mcode ∘ φ) = g.2.2.1 ∧ (wlistL X).map (mcode ∘ φ) = g.2.2.2 ∧
        t = fadj (ws X) (ws Y) (fbox (ws X) (ws Y) (s.mat A g.2.1)))

/-- Every physical base matrix is boxed at the sizes of its words. -/
theorem physBase_boxed : ∀ X Y t, PhysBase A lay nL φ X Y t → Boxed (ws Y) (ws X) t := by
  rintro X Y t ⟨g, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  · exact boxed_fbox _ _ _
  · exact boxed_fadj _ _ _

end Phys

section Gen

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Dt : M.WData}
variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} (φ : Λ ⊕ κ → s.Sym ⊕ s.Rem)

local notation "v" => s.view
local notation "Gw" => real (gl M.R M.D)

/-- The carrier letters: the letters of the model reached by the letter map. -/
def carrier (y : s.Sym ⊕ s.Rem) : Prop := ∃ z, φ z = y

/-- **Every physical literal intertwines with a generated map** (clause (I) with coherence maps). -/
theorem physBase_generated (hEx : s.Extra A) (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) {lay : RowsLayout}
    (hE : EncSizes lay.1.2.2.2.2 (carrier φ)) (her : s.rows lay.1.1 = s.kdim) (hec : s.cols lay.1.1 = 1)
    (hI : ∀ e ∈ intwReq v lay, e ∈ s.extra)
    (hcat : ∀ g ∈ lay.2.2.2.2.1, ∃ e ∈ s.catGens, e.2.2 = g.1 ∧ s.canonG e.1 = s.canonG g.2.2.1 ∧
      s.canonG e.2.1 = s.canonG g.2.2.2)
    (hW : WordEnc M.r (gl M.R M.D) (nLc (carrier φ) lay.1.2.2.2.2) (jLc (carrier φ) A lay.1.2.2.2.2)
      (s.mat A lay.1.1))
    (hn : ∀ x, nLc (carrier φ) lay.1.2.2.2.2 (φ x) = nL x) :
    ∀ X Y t, PhysBase A lay nL φ X Y t → ∃ g : Gw (wmap φ X) ⟶ Gw (wmap φ Y), Generated M.d Dt.G g ∧
      Intw M.r (SymPlGH.Decision.Diagram.wsize (nLc (carrier φ) lay.1.2.2.2.2) (wmap φ X))
        (SymPlGH.Decision.Diagram.wsize (nLc (carrier φ) lay.1.2.2.2.2) (wmap φ Y))
        (wenc M.r (gl M.R M.D) (nLc (carrier φ) lay.1.2.2.2.2) (jLc (carrier φ) A lay.1.2.2.2.2) (s.mat A lay.1.1)
          (wmap φ X))
        (wenc M.r (gl M.R M.D) (nLc (carrier φ) lay.1.2.2.2.2) (jLc (carrier φ) A lay.1.2.2.2.2) (s.mat A lay.1.1)
          (wmap φ Y)) g t := by
  set L := lay.1.2.2.2.2
  have hP : ∀ (W : Word (Λ ⊕ κ)), ∀ x ∈ wlistL (canonL ((wlistL W).map φ)), carrier φ x := by
    intro W x hx
    rw [wlistL_canonL] at hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨z, rfl⟩
  have hP' : ∀ (W : Word (Λ ⊕ κ)), ∀ x ∈ (wlistL W).map φ, carrier φ x := by
    intro W x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨z, rfl⟩
  have hsz : ∀ W : Word (Λ ⊕ κ), SymPlGH.Decision.Diagram.wsize (nLe L) (canonL ((wlistL W).map φ)) =
      SymPlGH.Decision.Diagram.wsize nL W := by
    intro W
    rw [← (wenc_carrier M (A := A) (s.mat A lay.1.1) _ (hP W)).1, ← wlistL_wmap, wsize_canon_wlistL,
      wsize_wmap φ hn]
  have key : ∀ (X Y : Word (Λ ⊕ κ)) (g : Image), g ∈ lay.2.2.2.2.1 → (wlistL X).map (mcode ∘ φ) = g.2.2.1 →
      (wlistL Y).map (mcode ∘ φ) = g.2.2.2 → ∃ f : Gw (wmap φ X) ⟶ Gw (wmap φ Y), Generated M.d Dt.G f ∧
        Intw M.r (SymPlGH.Decision.Diagram.wsize (nLc (carrier φ) L) (wmap φ X))
          (SymPlGH.Decision.Diagram.wsize (nLc (carrier φ) L) (wmap φ Y))
          (wenc M.r (gl M.R M.D) (nLc (carrier φ) L) (jLc (carrier φ) A L) (s.mat A lay.1.1) (wmap φ X))
          (wenc M.r (gl M.R M.D) (nLc (carrier φ) L) (jLc (carrier φ) A L) (s.mat A lay.1.1) (wmap φ Y)) f
          (s.mat A g.2.1) ∧
        s.rows g.2.1 = SymPlGH.Decision.Diagram.wsize nL Y ∧ s.cols g.2.1 = SymPlGH.Decision.Diagram.wsize nL X := by
    intro X Y g hg hx hy
    obtain ⟨e, he, he1, he2, he3⟩ := hcat g hg
    obtain ⟨f₀, hf₀, hr, hc, hi⟩ := image_intw M hEx hD hck hE her hec hI hg he he1 he2 he3
      (lx := (wlistL X).map φ) (ly := (wlistL Y).map φ) (by rw [List.map_map]; exact hx)
      (by rw [List.map_map]; exact hy) (hP' X) (hP' Y)
    obtain ⟨hX1, hX2⟩ := wenc_carrier M (A := A) (L := L) (s.mat A lay.1.1) _ (hP X)
    obtain ⟨hY1, hY2⟩ := wenc_carrier M (A := A) (L := L) (s.mat A lay.1.1) _ (hP Y)
    rw [← hX1, ← hX2, ← hY1, ← hY2] at hi
    obtain ⟨f, hf, hfi⟩ := wrap_coh M hW (wlistL_wmap φ X) (wlistL_wmap φ Y) (Generated.gen hf₀) hi
    exact ⟨f, hf, hfi, hr.trans (hsz Y), hc.trans (hsz X)⟩
  rintro X Y t ⟨g, hg, ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩⟩
  · obtain ⟨f, hf, hfi, hr, hc⟩ := key X Y g hg hx hy
    refine ⟨f, hf, ?_⟩
    rw [← mat_eq_fbox hr hc]
    exact hfi
  · obtain ⟨f, hf, hfi, hr, hc⟩ := key Y X g hg hx hy
    refine ⟨M.d.adjoint f, Generated.adjoint hf, ?_⟩
    rw [← mat_eq_fbox hr hc]
    convert hfi.adjoint using 2 <;> rw [wsize_wmap φ hn]

end Gen

end SymPlGH.Decision.Compile.Bal.RowsCert
