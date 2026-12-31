(* Questo documento fa parte della libreria digitale HELM (http://helm.cs.unibo.it)
   ed è distribuito ai sensi della licenza GNU GPL versione 2
*)

include "canale/albero/termine.ma".
include "canale/notazione/contesto.ma".

(* Categoria dei contesti lineari *******************************************)

(* Nota: un contesto lineare è un termine incompleto con una meta-variabile *)
(* Nota: metavariabili: C, D con grazie *)
inductive contesto: Type[0] ≝
| CM : contesto                      (* meta-variabile *)
| CN : (𝕍) → contesto → contesto     (* astrazione nominale *)
| CAh: contesto → termine → contesto (* applicazione di testa *)
| CAs: termine → contesto → contesto (* applicazione laterale*)
| CL : contesto → contesto           (* astrazione anonima *)
.

interpretation
  "contesto (Categoria)"
  'CategoriaC = (contesto).

interpretation
  "meta-variabile (contesto)"
  'Meta = (CM).

interpretation
  "astrazione nominale (contesto)"
  'AstrazioneNome x C = (CN x C).

interpretation
  "applicazione di testa (contesto)"
  'Applicazione C V = (CAh C V).

interpretation
  "applicazione laterale (contesto)"
  'Applicazione T C = (CAs T C).

interpretation
  "astrazione anonima (contesto)"
  'Astrazione C = (CL C).
