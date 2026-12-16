#!/usr/bin/env bash
# Run with bash book/build.sh. Pass -C to use only cached TeX resources.
set -euo pipefail
cd "$(dirname "$0")"
engine=$(command -v tectonic || printf '%s' "$HOME/software/bin/tectonic")
if [[ ! -x "$engine" ]]; then
    echo "Install Tectonic or add it to PATH." >&2
    exit 1
fi
(
    cd figures
    for name in crossing networks flux pairs holes twist swap joint conjugates allowed \
                sixsites groupbound ruler tangent separation supportsquare squarelevels \
                bondcircle crossdens cuboverts fieldedge trianglecost exchangefield oddsectors \
                shellfill biasrange dotscale pairpath pairareas bondtests \
                fourcosts spinplanes fragmentcuts selectedgap \
                gaps atomic scftrace scfmap scfpairs scfcooling scfvertex \
                spinbound spinplateau spindiamond spindisk spintransport \
                treephase fluxinverse bondphase ringcut branchregion squareflux threepaths \
                thermalcount thermalroot thermalresponse squarefit squarehidden squarecross \
                photonshift photonturn photoncut polarblocks polartransfer polarzero vibhop \
                pairpaths pairangle pairladder pairwindow pairprice bosepacket \
                scdisk scsquare scarea sccomplete scstep scweights scstatic \
                boseladder bosetangent bosecurves bosecancelgraph bosemag bosecloudplot \
                hcsite hcsigns hcballplot hcroute hcaccuracy hcladders \
                specpulseplot specweights speccut specsites specflipplot spechops specsteps \
                tdcircle tdwave tdrabiwalk tdbridge tdnode tdinitialplot tdsquareplot tdcopies \
                georadial geoplane geopairs geogain geographplot geosphereplot geodepart geotransfer \
                dark history kick \
                pumpsteps pumpcircles pumpreturn pumploops pumpchord pumpmeshplot pumpchargesplot pumpcamerafig pumptreeplot \
                rdmfibres rdmtriangle rdmcountplot rdmdiskplot rdmfieldplot rdmsections rdmcharge \
                wfproductplot wfspinplot wfprojectplot wfseparateplot wfmpplot wfclusterplot wfcountsplot wfcrossplot \
                gfsectors gfwidth gfhistories gflines gfsigns gfgaps gfambiguous gfstrength gfsample gfbranches \
                exdimer expaths exboundsplot explateauplot excolors exmoment exvacancy exshells \
                bathquestion bathmode bathsplit bathchainplot bathrankplot bathpoles bathprobes bathduality bathprob \
                volmesh volwrap volwalkplot volstepplot voledgeplot volsecantplot volfold volprofileplot voldimerplot \
                meshcells meshaltplot meshfourier meshsymbol meshsupportplot molbalance molpeaks molhalves molmeshplot molhydrogen molcut; do
        "$engine" "$@" "$name.tex"
    done
)
python3 statements.py
"$engine" "$@" lattice-dft.tex
