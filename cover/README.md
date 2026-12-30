# Cover of the thesis

| File | Content |
|---|---|
| `cover.tex` | all texts of the front cover, back cover and spine, with their positions and fonts |
| `artwork.py` | simulation and drawing of the curves (needs numpy, scipy and matplotlib) |
| `worldlines.npz` | result of the simulation, used by `artwork.py` |
| `artwork-front.pdf`, `artwork-back.pdf` | artwork of the first and last page of the thesis |
| `print.tex` | unfolded cover for the print shop: back cover, spine and front cover on one page |
| `artwork-print.pdf`, `dimensions.tex` | artwork and measurements for `print.tex`, written by `artwork.py` |
| `print.pdf` | result of `print.tex` |

## Changing texts

Edit `cover.tex` and compile the thesis. The front and back cover are inserted by `\frontcover` and `\backcover` in
`main.tex`. The summary and the text about the author on the back cover are still placeholders.

## Unfolded cover with spine

Ask the print shop for the width of the spine and the bleed (both in mm). From the root of the repository:

    python3 cover/artwork.py --spine 12 --bleed 3
    cd cover && pdflatex print.tex && pdflatex print.tex

The values 12 and 3 are only assumptions. `print.pdf` has the size (420 + spine + 2 bleed) x (297 + 2 bleed), and its
TrimBox marks the final size. The text of the spine is `\spinetext` in `cover.tex`; it needs a spine of at least about
6 mm. The curves run over the spine without a seam.

## Changing the artwork

The parameters are at the top of `artwork.py`:

- `SPIN`, `PAPER`: colors of the spin states and of the background. The spin states use the colors `figred`, `figblue` and
  `figgreen` of `conf/thesisconf.tex`. The background is also `coverpaper` in `cover.tex`.
- `LINE`, `DOT`: line width and size of the end points. `Y0`, `Y1`: vertical extent of the curves.
- `fade_out`: how the curves fade out on the back cover.
- `N`, `l`, `g`, `p`, `T`, `seed`: particles, spin states, coupling constant, elliptic nome, duration and random initial
  data. After changing one of these, run `python3 cover/artwork.py --solve`, which also checks that the spectrum of the
  Lax matrix is conserved. If `N` changes, also change the number of particles in `cover.tex`.

The simulation is also mentioned in the AI acknowledgments in `text/acknowledgements.tex`.
