module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesLoc
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonNames

/-!
# The unshaded bigon on records: the contents of the faces read by names (Theorem 14.10)

After the vacuum step the region maps of the state are read by the names of their legs (`vacMapN`). A content of the
record matches a region map at a rotation `t` of its reading (`FaceMatch`) as soon as the two agree at every
assignment of the names of the legs (`vac_content_names`). Read on the new legs, a region map of the vacuum step is
the old map on the old legs: for the disk `Φ` with the index of `a₁` (`vacMapN_disk`), for the face holding `a₂` the
old map times `ω_M` at `a₂` (`vacMapN_beyond`), for every other face the old map (`vacMapN_same`); and the old match
of a content reads it by names too (`content_names_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A content matches a map read on the rotated legs** when the two agree at every assignment of the names. -/
theorem vac_content_names {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N' O' : List ℕ} {t' : ℕ} (hnd : N'.Nodup)
    (hO : O' = N'.rotate t') {R' C' : List ℕ → ℂ}
    (h : ∀ ℓ : ℕ → ℕ, Valid dim (N'.map ltr) (N'.map ℓ) → R' (O'.map ℓ) = C' (N'.map ℓ)) :
    ∀ l, Valid dim (N'.map ltr) l → R' (l.rotate t') = C' l := by
  intro l hl
  have hlen : l.length = N'.length := by rw [valid_length hl, List.length_map]
  have e : N'.map (assign (fun _ => 0) N' l) = l := map_assign _ N' l hnd hlen
  have := h (assign (fun _ => 0) N' l) (by rw [e]; exact hl)
  rw [e, hO, List.map_rotate, e] at this
  exact this

/-- **The old match of a content, read by names.** -/
theorem content_names_old {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N O : List ℕ} {t : ℕ} (hO : O = N.rotate t)
    {R C : List ℕ → ℂ} (h : ∀ l, Valid dim (N.map ltr) l → R (l.rotate t) = C l) (ℓ : ℕ → ℕ)
    (hv : Valid dim (N.map ltr) (N.map ℓ)) : R (O.map ℓ) = C (N.map ℓ) := by
  rw [hO, List.map_rotate]; exact h _ hv

section Maps

variable {M : Letter} {a₁ a₂ : ℕ} {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ} {R : List ℕ → ℂ} {O O' : List ℕ}

theorem map_assign_sub (hsub : ∀ n ∈ O, n ∈ O') (ℓ : ℕ → ℕ) :
    O.map (assign (fun _ => 0) O' (O'.map ℓ)) = O.map ℓ :=
  List.map_congr_left fun n hn => assign_map_of_mem _ ℓ O' (hsub n hn)

/-- **The disk after the vacuum step, read by names.** -/
theorem vacMapN_disk (h₁ : a₁ ∈ O') (hsub : ∀ n ∈ O, n ∈ O') (ℓ : ℕ → ℕ) :
    vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = Φ (O.map ℓ) (ℓ a₁) := by
  simp only [vacMapN, h₁, ↓reduceIte, map_assign_sub hsub, assign_map_of_mem _ ℓ O' h₁]

/-- **The face holding `a₂` after the vacuum step, read by names.** -/
theorem vacMapN_beyond (h₁ : a₁ ∉ O') (h₂ : a₂ ∈ O') (hsub : ∀ n ∈ O, n ∈ O') (ℓ : ℕ → ℕ) :
    vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = R (O.map ℓ) * vac M (ℓ a₂) := by
  simp only [vacMapN, h₁, h₂, ↓reduceIte, map_assign_sub hsub, assign_map_of_mem _ ℓ O' h₂]

/-- **Every other face after the vacuum step, read by names.** -/
theorem vacMapN_same (h₁ : a₁ ∉ O') (h₂ : a₂ ∉ O') (hsub : ∀ n ∈ O, n ∈ O') (ℓ : ℕ → ℕ) :
    vacMapN M a₁ a₂ Φ vac O O' R (O'.map ℓ) = R (O.map ℓ) := by
  simp only [vacMapN, h₁, h₂, ↓reduceIte, map_assign_sub hsub]

end Maps

/-- **A face of a record matched by a face of a state, from its entries and its content read by names**: the
entries of the darts of the face match, the state lists it from some dart, its reading is a rotation of the reading of
that listing, its legs are distinct, and its map agrees with the content at every assignment of the names. -/
theorem faceMatch_of_entries {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [DecidableEq Dt] {m : ℕ}
    {e : Dt ≃ Fin m} (dc : Deco Dt) (ltr : ℕ → Letter) (f : List ℕ × List (List RItem) × ℕ) (ds : List Dt)
    (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item)
    (hE : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      dc.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    {j : ℕ} (hds : ds = (dartsOf e f.1).rotate j) {s : ℕ} (hrd : rd = (dc.reading ds).rotate s)
    (hnd : (itemLegs rd).Nodup)
    (hC : ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map ltr)
        ((readingLegs r.program nm (Record.faceReading f)).map ℓ) →
      R ((itemLegs rd).map ℓ) = contentMap K r f.2.2 ((readingLegs r.program nm (Record.faceReading f)).map ℓ)) :
    FaceMatch K r nm e dc.entry ltr f ds R rd := by
  obtain ⟨t₀, ht₀⟩ := reading_rotate_of_entries dc r.program nm hE j
  set N := readingLegs r.program nm (Record.faceReading f) with hN
  have hrd' : rd = (N.map Sum.inl).rotate (t₀ + s) := by
    rw [hrd, hds, ht₀, List.rotate_rotate]; rfl
  have hleg : itemLegs rd = N.rotate (t₀ + s) := by
    rw [hrd', ← List.map_rotate, itemLegs_map_inl]
  refine ⟨hE, j, t₀ + s, hds, hrd', ?_⟩
  have hNnd : N.Nodup := (List.nodup_rotate).mp (hleg ▸ hnd)
  exact vac_content_names hNnd hleg fun ℓ hv => hC ℓ hv

end SymPlGH.Paper.Section14Record
